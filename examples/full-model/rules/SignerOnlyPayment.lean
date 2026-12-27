import Jaune.FrameRun.Views

/-!
# signer-only-payment

"Every successful call with calldata carries a signature of the signer in storage slot 0 over
this account, this chain, the nonce, a recipient and an amount. It ends in a world that a
message of that amount to that recipient leaves."

A wallet asks this of a single-signer account before it shows the account as the user's own:
is my key the one that this account obeys, and does every call that changes anything need a
signature of my key, for this account, this chain, this nonce, a recipient and an amount?

The first part is the strong one. The second part, `Sent`, says less than "the account sends
exactly that payment and does nothing else": see its comment.

The rule uses the definitions of Jaune, the model of the EVM, and nothing else: no lifted
program, no certificate, no proof library, no particular account.

What a reader needs from the model:

* A `Frame` is a message with the state it is entered on: the code to run, the calldata,
  caller, value, gas, the remaining call depth, the static flag, the block and the world
  state.
* `enter frame = .run start` says that the machine starts to run code for the frame, and
  `start` is where: program counter 0, the context of the message, an empty stack, no memory,
  no return data and the gas of the message. Every frame of the model that runs code starts
  this way, for a transaction and for a call inside one. `enter frame = .done result` says
  that the frame has its result without running code: a precompiled contract answered, or the
  value could not be moved.
* `Frame.Run start (.exit out)` is an execution of one frame: the code `start.context.code`
  runs from `start` and ends with `out`. `out` is `.ok (.finished output post)` after STOP,
  RETURN or SELFDESTRUCT, and after the last byte of the code, which the model reads as STOP.
  It is `.ok (.reverted ..)` after REVERT and `.ok (.halted ..)` after an exceptional halt.
* `start.context.recipient` is the account that the code runs for: the address that ADDRESS
  reads, the account whose storage SLOAD and SSTORE use and whose balance a CALL with value
  spends.
* `s.storageValue a k` is the storage word of account `a` at key `k` in the machine state
  `s`, and `s.code a` is the code of `a`. `s.state` is the accounts of the world: nonce,
  balance, code and storage of each. Transient storage and logs are not part of it.
* `Bytes.keccak` is Keccak-256, and `Precompile.ecrecover` is the precompiled contract at
  address 1. It reads the calldata and the gas it may spend, and nothing else.
* `callMessage ctx gas value caller target codeAddress true false data code p` is the message
  that a CALL instruction sends from a frame with the context `ctx`: `value` from `caller` to
  `target`. A `Frame` is such a message with the machine state it is sent from.
* `settle frame exit` turns the end of a frame's execution into its result:
  `.success output gas meter world substate trail` when the frame ended without an error, with
  the world it leaves; `.revert ..` and `.halt ..` otherwise.
-/

open Jaune

namespace SignerOnlyPayment

/-- The forks the rule speaks about: Prague, Osaka and the two blob-parameter forks after
Osaka. It says nothing about earlier forks or about Amsterdam. -/
def Covered (fork : Fork) : Prop :=
  fork = .prague ∨ fork = .osaka ∨ fork = .bpo1 ∨ fork = .bpo2

/-- The calldata word that starts at byte `i`. Bytes after the end of the calldata count as
zero, as CALLDATALOAD reads them. -/
def word (data : Bytes) (i : Nat) : U256 := Bytes.toU256 (data.sliceD i 32 0)

/-- The word in storage slot 0 of the account when the frame starts: the signer. -/
def signer (start : Frame.Running) : U256 := start.state.storageValue start.context.recipient 0

/-- The word in storage slot 2 of the account when the frame starts: the nonce of the next
payment. -/
def nonce (start : Frame.Running) : U256 := start.state.storageValue start.context.recipient 2

/-- The 150 bytes that are signed, in the form of EIP-191 with version byte 0: `0x19`, `0x00`,
the 20 bytes of the account, the chain id as a word, the nonce, and the first two words of the
calldata: the recipient and the amount. The whole recipient word is signed, also the twelve
bytes above the address. -/
def message (start : Frame.Running) : Bytes :=
  [0x19, 0x00] ++ start.context.recipient.toBytes ++
    start.context.block.chainId.toU256.toBytes ++ (nonce start).toBytes ++
    (word start.context.calldata 0).toBytes ++ (word start.context.calldata 32).toBytes

/-- The 128 bytes that the account hands to ECRECOVER: the Keccak-256 of the message, and the
calldata bytes 64 to 159, which hold `v`, `r` and `s` as three words. -/
def request (start : Frame.Running) : Bytes :=
  (message start).keccak.toBytes ++ start.context.calldata.sliceD 64 96 0

/-- What the precompiled contract ECRECOVER answers for `input` when its charge is paid: the
recovered address as a word of 32 bytes, or no bytes when `v` is neither 27 nor 28, when `r`
or `s` is zero or not below the order of the curve, or when no key fits. The precompiled
contract reads the input and the gas it may spend. The fork named here is not read. -/
def recovered (input : Bytes) : Bytes :=
  match Precompile.ecrecover { calldata := input, gasLeft := Gas.ecrecover, fork := .prague } with
  | .ok _ output => output
  | .error _ _ => []

/-- A call to address 1 reaches the precompiled contract: when the frame starts, the account
at address 1 holds no delegation of EIP-7702. With such a delegation the machine runs the
code that address 1 delegates to in place of ECRECOVER. Setting one takes a signature by the
key of address 1. -/
def Direct (start : Frame.Running) : Prop := getDelegatedCodeAddress (start.state.code 1) = none

/-- The machine processes the frame `frame` with the result `result`. It moves the value of
the message from the caller to the target, which fails when the caller's balance is too
small. Then a precompiled contract answers at once, or the code of the message runs: the frame
has an execution, and `result` is what that execution's end settles to. -/
def Processed (frame : Frame) (result : Except Fault Frame.Result) : Prop :=
  match enter frame with
  | .done answer => result = answer
  | .run running =>
    ∃ raw, Nonempty (Frame.Run running (.exit raw)) ∧ result = raw >>= settle frame

/-- What the rule says about the payment itself. There is a machine state `parent` in which
storage slot 2 of the account holds the nonce plus one, as a number. From `parent` the machine
processes a message from the account to the address in the first calldata word, with the
second calldata word as value, with no calldata, and with the value to be moved. The result is
a success, and the world state at the end of the frame is the world state that this message
leaves.

The address is the low 160 bits of the first calldata word. The gas of the message, the code
that runs for it, the address that code is taken from and whether precompiled contracts are
switched off for it are not said: some exist. So this does not say that the code of the
recipient is what ran.

Of `parent` this says the word in slot 2 and nothing else. It does not say that the frame was
ever in that state, and it does not say that the balances, the code and the other storage
words are in `parent` what they were when the frame started. So this is less than "the account
handed the payment over and did nothing before". `Tied` in
`unported/rules/SignerOnlyPaymentCandidates.lean` says more and is not proved for any account. -/
def Sent (start : Frame.Running) (post : Frame.State) : Prop :=
  ∃ (parent : Frame.State) (gas : Nat) (codeAddress : Address) (code : ByteArray)
      (noPrecompiles : Bool) (output : Bytes) (gasLeft : Nat) (meter : StateGasMeter)
      (world : World) (substate : Substate) (trail : Trail),
    (parent.storageValue start.context.recipient 2).toNat = (nonce start).toNat + 1 ∧
    Processed
      ⟨callMessage start.context gas (word start.context.calldata 32) start.context.recipient
        (word start.context.calldata 0).toAddress codeAddress true false [] code noPrecompiles,
        parent⟩
      (.ok (.success output gasLeft meter world substate trail)) ∧
    post.state = world.state

/-- What a successful call with calldata is. The calldata has exactly 160 bytes: recipient,
amount, `v`, `r`, `s`. The signer is not zero. ECRECOVER answers for the request with exactly
the 32 bytes of the signer's word. And `Sent` holds, with what it leaves unsaid. -/
def Authorized (start : Frame.Running) (post : Frame.State) : Prop :=
  start.context.calldata.length = 160 ∧ signer start ≠ 0 ∧
    recovered (request start) = (signer start).toBytes ∧ Sent start post

end SignerOnlyPayment

open SignerOnlyPayment in
/-- **signer-only-payment.** `expected` is the signer that the wallet expects, and `primary`
is the word that storage slot 0 of the account holds, both as numbers. The rule says three
things.

The signer is not zero, and slot 0 holds it.

Take any frame that the machine starts to run for a message, with `code` as its code, for an
account whose slot 0 holds that word when the frame starts, in a world where address 1 holds
no delegation. Take any execution of that frame that ends without an error. If the calldata
is empty, the accounts of the world are at the end what they were at the start: the account
keeps what it was sent. If the calldata is not empty, the call is `Authorized`: 160 bytes of
calldata, a signature that ECRECOVER resolves to the signer, over this account, this chain,
the nonce in slot 2, the recipient word and the amount, and `Sent`: the world at the end is
one that a message of that amount to the recipient leaves, from some state in which slot 2
holds the next nonce.

Caller, value, gas, depth, static or not, the rest of the world state and the block are
arbitrary. The frame can be the first of a transaction or a call inside one. A DELEGATECALL
into the code counts, with the storage and the balance of the account that made it.

A number of 2^160 or more is no address, and ECRECOVER answers with an address or with
nothing. So when the rule holds for such a signer, no call with calldata succeeds. No storage
word is 2^256 or more: for such a number as both inputs the third part speaks about no frame.
A checker reads `primary` from storage and never asks that.

The calldata is shorter than 2^256 bytes, as all calldata is. The model's CALLDATASIZE wraps
at 2^256, so without this bound a message that cannot exist could reach the code path for
empty calldata. -/
def SignerOnlyPayment (code : ByteArray) (primary expected : Nat) : Prop :=
  expected ≠ 0 ∧ primary = expected ∧
  ∀ (frame : Frame) (start : Frame.Running) (output : Bytes) (post : Frame.State)
    (_ : Frame.Run start (.exit (.ok (.finished output post)))),
    enter frame = .run start →
    start.context.code = code → Covered start.context.block.fork →
    start.context.calldata.length < 2 ^ 256 →
    (signer start).toNat = primary → Direct start →
    if start.context.calldata.length = 0 then post.state = start.state.state
    else Authorized start post
