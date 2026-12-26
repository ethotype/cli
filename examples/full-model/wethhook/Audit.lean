import lib.Audit
import wethhook.Lifted
import wethhook.ManagerOnlyEntry

/-!
What the theorems about WETHHook rest on. See `lib/Audit.lean` for what the walk reports and
when it fails.
-/

-- The certificate and what Blanc's soundness theorems give for it.
-- `lift_prefix_spine` names `node_prefix_spine` only inside its proof.
#audit Wethhook.cert_check Wethhook.lifted Wethhook.lifted_prefix through Blanc.Lift.node_prefix_spine

-- The theorem. `Wethhook.lifted_prefix` names `lift_prefix_spine` only inside its proof.
#audit Wethhook.manager_only_entry through Blanc.Lift.node_prefix_spine

-- The rule: what its statement refers to, and what its module imports.
#audit ManagerOnlyEntryMainnet
#imports rules.ManagerOnlyEntry

#imports wethhook.ManagerOnlyEntry
