import FormalRV.QParamSpecPPM.AccessSummary
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Expose actual saved PPM constructors for the existing access analysis. This tactic
only changes a goal by definitional equality; it does not discharge any obligation. -/

namespace FormalRV.QParamSpecPPM.AccessSyntax

open Lean Meta Elab Tactic FormalRV.QParamPPM

private partial def expose (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr) :
    MetaM Expr := do
  if let some result := (← cache.get)[e]? then return result
  let ty ← whnf (← inferType e)
  unless ty.isConstOf ``QParamPPMAST do return e
  let .ok value := Kernel.whnf (← getEnv) (← getLCtx) e
    | throwError "kernel could not expose access syntax"
  unless value.getAppFn.isConst do return value
  unless (← getConstInfo value.getAppFn.constName!).isCtor do return value
  let result := mkAppN value.getAppFn (← value.getAppArgs.mapM (expose cache))
  cache.modify (·.insert e result)
  return result

elab "qppm_expose_access_syntax" : tactic => withMainContext do
  let goal ← getMainGoal
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let target ← Meta.transform (← instantiateMVars (← goal.getType)) (pre := fun e => do
    if ← isProof e then return .done e
    let ty ← whnf (← inferType e)
    if ty.isConstOf ``QParamPPMAST then return .done (← expose cache e)
    return .continue)
  replaceMainGoal [← goal.replaceTargetDefEq target]

end FormalRV.QParamSpecPPM.AccessSyntax
