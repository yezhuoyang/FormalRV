import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-!
Scope control: a lower bound for fixed macro tasks is not automatically a lower bound for every
legal execution of the source CFG. The existing empty-loop text has a certified zero-time execution,
while the legacy task projection reserves one loop period. No existing theorem is contradicted:
its feasibility premise refers to the more restrictive macro-task model.
-/

namespace FormalRV.Examples.SystemAudit.LowerBoundScopeControls

open FormalRV.QParamSpecSys

sys_certify_resources from "FormalRV/Examples/SystemAudit/empty_loop.sysprog"

def projectedTasks := tasksOfRegion timing program.env program.gadgets program.body

/-- This is a complete admitted source execution, not an unvalidated proposed schedule. -/
theorem source_finishes_at_zero : TextResourceAudit.Matches certificate 1 0 := by
  decide +kernel

/-- `max trips 1` in the legacy macro projection charges an unexecuted loop iteration. -/
theorem macro_critical_path_is_one_period : criticalPath timing projectedTasks = 100 := by
  decide +kernel

/-- Therefore that projection's critical path is not a universal source-execution lower bound. -/
theorem projected_bound_exceeds_admitted_execution :
    TextResourceAudit.completionNs timing program.env ops < criticalPath timing projectedTasks := by
  rw [macro_critical_path_is_one_period]
  have h := source_finishes_at_zero.2
  change TextResourceAudit.completionNs timing program.env ops = 0 at h
  omega

#verify_clean source_finishes_at_zero
#verify_clean macro_critical_path_is_one_period
#verify_clean projected_bound_exceeds_admitted_execution

end FormalRV.Examples.SystemAudit.LowerBoundScopeControls
