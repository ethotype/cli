import RequireBoth
import Ethotype.PhoneFirst

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Check the compiled runtime on all eight combinations of approval flags.
theorem PhoneFirst.require_both : RequireBoth PhoneFirst.code := by
  intro phone laptop admin
  cases phone <;> cases laptop <;> cases admin <;> decide +kernel
