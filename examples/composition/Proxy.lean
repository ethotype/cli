import Delegates
import Ethotype.Proxy

-- The immediate operand of PUSH1 is the storage slot.
theorem Proxy.delegates : Delegates Proxy.code := by rfl
