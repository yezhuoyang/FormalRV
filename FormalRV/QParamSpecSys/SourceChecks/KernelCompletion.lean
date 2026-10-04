import FormalRV.QParamSpecSys.SourceChecks.CompletionAssembly

/-! Optional closed-goal evaluation for the existing source-completion obligation.
This changes proof construction only: the same Boolean check is proved in Lean's kernel.
Parametric goals retain the structural assembler. No native-decide axiom is used. -/
namespace FormalRV.QParamSpecSys.KernelCompletion
open Lean Elab Tactic

syntax "completion_by_kernel" : tactic
elab_rules : tactic
  | `(tactic| completion_by_kernel) => do
      let target ← getMainTarget
      if target.hasFVar then
        evalTactic (← `(tactic| completion_by_parts))
      else
        evalTactic (← `(tactic| decide +kernel))

end FormalRV.QParamSpecSys.KernelCompletion
