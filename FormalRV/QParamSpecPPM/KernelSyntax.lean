import Lean.Elab.Tactic
import Lean.Elab.Tactic.Decide
import Lean.Meta.CollectFVars

/-! Check definitional syntax equations directly in Lean's kernel and cache the result.
The explicit lambda over local parameters avoids native evaluation and universal decision
instances. An incorrect equation is rejected by the kernel when adding the auxiliary lemma. -/

namespace FormalRV.QParamSpecPPM.KernelSyntax

open Lean Meta Elab Tactic

elab "qppm_kernel_rfl" : tactic => withMainContext do
  let goal ← getMainGoal
  let expected ← instantiateMVars (← goal.getType)
  unless expected.isAppOfArity ``Eq 3 do
    throwError "qppm_kernel_rfl expects an equality"
  let proof ← mkEqRefl expected.getAppArgs[2]!
  let used ← (collectFVars {} expected).addDependencies
  let vars := (← getLCtx).getFVarIds.filter used.fvarSet.contains |>.map mkFVar
  let closedType ← instantiateMVars (← mkForallFVars vars expected
    (generalizeNondepLet := false))
  let closedProof ← instantiateMVars (← mkLambdaFVars vars proof
    (generalizeNondepLet := false))
  let levels := (collectLevelParams {} closedType).params.toList
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma levels closedType closedProof
  -- Let declarations remain definitions in the auxiliary lemma, not arguments to it.
  let args ← vars.filterM fun v ↦ return !(← v.fvarId!.getDecl).isLet (allowNondep := true)
  goal.assign (mkAppN (mkConst name (levels.map .param)) args)
  replaceMainGoal []

end FormalRV.QParamSpecPPM.KernelSyntax
