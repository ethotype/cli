import OwnCodeOnly
import Ethotype.Proxy

-- Six arguments, then DELEGATECALL.
theorem Proxy.not_own_code_only : ¬ OwnCodeOnly Proxy.code := by
  unfold OwnCodeOnly
  decide +kernel
