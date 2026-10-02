import FormalRV.QParamSpecPPM.CircuitRecordSSA
import FormalRV.QParamSpecPPM.ScopedSSAConditions

/-! Expose the actual allocated circuit before checking its record projection. Kernel
reduction handles allocator maps and substitutions; symbolic natural parameters remain
intact for arithmetic. The tactic changes neither allocation nor the proof obligation. -/

namespace FormalRV.QParamSpecPPM.CircuitRecordConditions

open Lean Meta Elab Tactic FormalRV.Shor.Program.GateLang

private partial def exposeSyntax (e : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType e)
  if !(ty.isConstOf ``Circ || ty.isConstOf ``GExpr) then return e
  let .ok w := Kernel.whnf (← getEnv) (← getLCtx) e
    | throwError "kernel could not expose allocated circuit syntax"
  unless w.getAppFn.isConst do return w
  unless (← getConstInfo w.getAppFn.constName!).isCtor do return w
  return mkAppN w.getAppFn (← w.getAppArgs.mapM exposeSyntax)

elab "qppm_expose_circuit_records" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← Meta.transform (← g.getType) (pre := fun e => do
    if e.isAppOfArity ``CircuitRecordSSA.view 2 then
      return .done (mkApp2 (mkConst ``CircuitRecordSSA.view) e.getAppArgs[0]!
        (← exposeSyntax e.getAppArgs[1]!))
    return .continue)
  replaceMainGoal [← g.replaceTargetDefEq t]

end FormalRV.QParamSpecPPM.CircuitRecordConditions
