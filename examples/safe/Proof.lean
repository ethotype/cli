import SafeImplementation
import Ethotype.Proxy

-- The proxy bytecode is fixed at proof time. The wallet supplies these three words.
def evaluate (chainId slot0 implementation : Nat) : Bool :=
  chainId == 1 && !(implementation == 0) && slot0 % 2^160 == implementation

theorem Proxy.safe_implementation (chainId slot0 implementation : Nat) :
    SafeImplementation Proxy.code chainId slot0 implementation ↔
      evaluate chainId slot0 implementation = true := by
  unfold SafeImplementation
  -- The kernel computes the size and the number of the bytes. The rest is about the inputs.
  refine (and_iff_right (by decide +kernel)).trans ((and_iff_right (by decide +kernel)).trans ?_)
  simp [evaluate, and_assoc]
