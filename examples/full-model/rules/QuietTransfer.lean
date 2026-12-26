import Jaune.FrameRun.Views

/-!
# quiet-transfer

"`transfer` and `transferFrom` execute no call to another contract."

A lending market asks this of a token: "The token should not re-enter Morpho on `transfer`
nor `transferFrom`."

The rule uses the definitions of Jaune, the model of the EVM, and nothing else: no lifted
program, no certificate, no proof library, no particular token.

What a reader needs from the model:

* A `Frame` is a message with the state it is entered on: the code to run, the calldata,
  caller, value, gas, the remaining call depth, the static flag, the block and the world
  state.
* `enter frame = .run start` says that the machine starts to run code for the frame, and
  `start` is where: program counter 0, the context of the message, an empty stack, no memory,
  no return data and the gas of the message. Every frame of the model that runs code starts
  this way, for a transaction and for a call inside one. `start.context` is what the
  instructions read of the message: `code`, `calldata`, `caller`, `block`.
* `Frame.Run start (.exit out)` is an execution of one frame: the code runs from `start` and
  ends with `out`. `out` is `.ok (.finished ..)` after STOP, RETURN or SELFDESTRUCT,
  `.ok (.reverted ..)` after REVERT and `.ok (.halted ..)` after an exceptional halt.
* `step` executes one instruction. Its answer is `.spawn` exactly when CALL, CALLCODE,
  DELEGATECALL, STATICCALL, CREATE or CREATE2 has passed its own checks and starts a message.
* `Frame.Run.rawNodes run` lists every point at which `step` was taken during the execution
  `run`, in order, the points inside the frames below it included. A point is a
  `Frame.Run.Node`, and `n.start` is the program counter, the context and the state there.
-/

open Jaune

namespace QuietTransfer

/-- The first four bytes of a call of `transfer(address,uint256)`. -/
def transfer : Bytes := [0xa9, 0x05, 0x9c, 0xbb]

/-- The first four bytes of a call of `transferFrom(address,address,uint256)`. -/
def transferFrom : Bytes := [0x23, 0xb8, 0x72, 0xdd]

/-- The calldata selects one of the two functions. Nothing is asked of the bytes after the
first four: missing or malformed arguments are included. -/
def Selected (data : Bytes) : Prop :=
  data.take 4 = transfer ∨ data.take 4 = transferFrom

/-- The forks the rule speaks about: Prague, Osaka and the two blob-parameter forks after
Osaka. It says nothing about earlier forks or about Amsterdam. -/
def Covered (fork : Fork) : Prop :=
  fork = .prague ∨ fork = .osaka ∨ fork = .bpo1 ∨ fork = .bpo2

/-- At this point of an execution the instruction starts a message: a call of any kind or a
creation, to any address, with or without value. -/
def Calls (n : Frame.Run.Node) : Prop :=
  ∃ child pending pc, step n.start = .ok (.spawn child pending pc)

end QuietTransfer

open QuietTransfer in
/-- **quiet-transfer.** Take any frame that the machine starts to run for a message, with
`code` as its code and with calldata that begins with the selector of `transfer` or of
`transferFrom`. Take any execution of that frame, whatever its outcome. Then no instruction of
that execution starts a message.

Caller, value, gas, depth, static or not, the account the code runs for, the world state and
the block are arbitrary.

The calldata is shorter than 2^256 bytes, as all calldata is. The model's CALLDATASIZE
wraps at 2^256, so without this bound a message that cannot exist could reach the code path
for calldata shorter than four bytes. -/
def QuietTransfer (code : ByteArray) : Prop :=
  ∀ (frame : Frame) (start : Frame.Running) (out : Except Fault Frame.Exit)
    (run : Frame.Run start (.exit out)),
    enter frame = .run start →
    start.context.code = code → Covered start.context.block.fork →
    start.context.calldata.length < 2 ^ 256 → Selected start.context.calldata →
    ∀ n ∈ Frame.Run.rawNodes run, ¬ Calls n
