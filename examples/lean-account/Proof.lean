import LeanAccount
import Ethotype.Proxy

def evaluate (impl count nonce verifier key bootloader expectedVerifier signer : Nat) : Bool :=
  decide (impl = bootloader ∧ count = 1 ∧ nonce = 0 ∧ verifier = expectedVerifier ∧
    0 < bootloader ∧ bootloader < 2^160 ∧ 0 < verifier ∧ verifier < 2^160 ∧
    0 < signer ∧ signer < 2^160 ∧ key = signer * 2^96 + 40)

theorem Proxy.lean_account (impl count nonce verifier key bootloader expectedVerifier signer : Nat) :
    LeanAccount Proxy.code impl count nonce verifier key bootloader expectedVerifier signer ↔
      evaluate impl count nonce verifier key bootloader expectedVerifier signer = true := by
  unfold LeanAccount
  -- The kernel computes the size and the number of the bytes. The rest is about the inputs.
  refine (and_iff_right (by decide +kernel)).trans ((and_iff_right (by decide +kernel)).trans ?_)
  simp [evaluate]
