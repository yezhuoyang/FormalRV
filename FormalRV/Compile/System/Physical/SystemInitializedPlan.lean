import FormalRV.Compile.System.Physical.SystemInterleavedPlan

/-! Proof-carrying initialization readers. Successful output contains the reconstructed plan
and its full-arena initialization theorem. Code-state checking, caller framing and machine/SSA
admission remain separate obligations; no clean input is assumed by these readers. -/
namespace FormalRV.Compile.SystemInitializedPlan

set_option autoImplicit false

open FormalRV.System.SysProg

def readContiguous {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) :
    Option {plan : SystemPreparationPlan.Plan env block ops //
      SystemPreparationContract.Initializes plan} := do
  let plan ← SystemPreparationPlan.read env block ops
  if accepted : SystemResetCoverage.covers plan.prepared = true then
    some ⟨plan, SystemPreparationContract.initializes_checked plan accepted⟩
  else none

def readMixed {n : Nat} (env : String → Nat) (block : SystemEncoder.Block n)
    (ops : List SysOp) :
    Option {plan : SystemInterleavedPlan.Plan env block ops //
      SystemInterleavedPlan.Initializes plan} := do
  let plan ← SystemInterleavedPlan.read env block ops
  if accepted : SystemResetCoverage.covers plan.view.prepared = true then
    some ⟨plan, SystemInterleavedPlan.initializes_checked plan accepted⟩
  else none

#verify_clean readContiguous
#verify_clean readMixed

end FormalRV.Compile.SystemInitializedPlan
