import FormalRV.QParamSpecPPM.GuardedProductionFrontend
import FormalRV.QParamSpecPPM.GuardedProductionGuards
import FormalRV.QParamSpecPPM.ProductionConditions

/-! Kernel-checked reduction of generated guarded address and scalar obligations. -/

namespace FormalRV.QParamSpecPPM.GuardedProductionConditions

open Lean Meta Elab Tactic

elab "qppm_reduce_guarded" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  unless target.getAppFn.isConstOf ``GuardedProductionDraft.Draft.conditions do
    throwError "qppm_reduce_guarded expects a generated guarded Draft.conditions goal"
  let reduced ← withTransparency .all <| reduce target false false true
  replaceMainGoal [← goal.replaceTargetDefEq reduced]

elab "qppm_reduce_guarded" " at " name:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let fvar ← getFVarId name
  let target ← inferType (mkFVar fvar)
  unless target.getAppFn.isConstOf ``GuardedProductionDraft.Draft.conditions do
    throwError "qppm_reduce_guarded expects a generated guarded Draft.conditions hypothesis"
  let reduced ← withTransparency .all <| reduce target false false true
  replaceMainGoal [← goal.replaceLocalDeclDefEq fvar reduced]

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

/-! Reflexivity is reserved for syntax. Reducing symbolic Nat expressions to recursors
both duplicates work and hides their arithmetic structure from omega. Closed values use
frontend numerals, and every target replacement is checked for definitional equality. -/

elab "qppm_syntax_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnf (← g.getType)
  unless t.isAppOfArity ``Eq 3 do throwError "not an equality"
  if (← whnf t.getAppArgs[0]!).isConstOf ``Nat then throwError "scalar equality"
  withTransparency .all <| g.refl
  replaceMainGoal []

elab "qppm_reduce_closed_scalars" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← Meta.transform (← g.getType) (pre := fun e => do
    if ← isProof e then return .done e
    if e.isApp && !e.hasFVar && !e.hasMVar && !e.hasLooseBVars then
      if (← whnf (← inferType e)).isConstOf ``Nat then
        let v ← withTransparency .all <| whnf e
        if let some n := v.rawNatLit? then return .done (mkNatLit n)
      else if (← whnf (← inferType e)).isConstOf ``Bool then
        let v ← withTransparency .all <| whnf e
        if v.isConstOf ``Bool.true || v.isConstOf ``Bool.false then return .done v
    return .continue)
  replaceMainGoal [← g.replaceTargetDefEq t]

private partial def splitChecks (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← withTransparency .all <| whnf (← g.getType)
  if t.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    return (← gs.mapM splitChecks).flatten
  else if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  else if t.isForall then
    let (_, g') ← g.intro1
    splitChecks g'
  else
    return [← g.replaceTargetDefEq t]

elab "qppm_split_guarded" : tactic => withMainContext do
  unless (← (← getMainGoal).getType).getAppFn.isConstOf
      ``GuardedProductionDraft.Draft.conditions do
    throwError "qppm_split_guarded expects generated guarded conditions"
  let gs ← splitChecks (← getMainGoal)
  replaceMainGoal gs

/-- Separate allocator syntax from scalar arithmetic. Client definitions expose the
parameter environment and placement; closed counts and flags are reduced once. -/
elab "qppm_solve_guarded" "[" defs:ident,* "]" : tactic => do
  let userDefs := defs.getElems
  evalTactic (← `(tactic| (
      qppm_split_guarded
      all_goals try simp [$[$userDefs:ident],*, nexpr_eval, ProductionDraft.Context.cfg,
        ProductionDraft.Context.cfgAt,
        ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart,
        ScopedPacketProducer.loopInside,
        ToCirc.mWidth, ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound,
        FormalRV.Symbolic.NExpr.freeVars, RunCertificateProducer.check, GuardedProductionDraft.of_plain,
        ScopedCalls.addIndex, ScopedCalls.mulIndex, loopOrdinal, loopPitch] at *
      all_goals try qppm_syntax_rfl
      all_goals try simp [ScopedRunAllocation.preparationCount, ScopedCheckedRun.merged,
        ProductionDraft.run, ProductionDraft.rz, ProductionDraft.normalize, ProductionDraft.printedMeasure,
        GuardedProductionDraft.seq,
        GuardedProductionDraft.of_plain, GuardedProductionDraft.cif,
        GuardedProductionDraft.targetAssociation, nexpr_eval, $[$userDefs:ident],*,
        ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart, ProductionDraft.Context.cfg,
          ProductionDraft.Context.cfgAt,
        ScopedPacketProducer.loopInside, ToCirc.mWidth, ToCirc.recordPitch,
        FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars,
        ScopedCalls.addIndex, ScopedCalls.mulIndex, loopOrdinal, loopPitch] at *
      all_goals qppm_reduce_closed_scalars
      all_goals try simp [ScopedRunAllocation.preparationCount, ScopedCheckedRun.merged,
        ProductionDraft.run, ProductionDraft.rz, ProductionDraft.normalize, ProductionDraft.printedMeasure,
        GuardedProductionDraft.seq,
        GuardedProductionDraft.of_plain, GuardedProductionDraft.cif,
        GuardedProductionDraft.targetAssociation, nexpr_eval, $[$userDefs:ident],*,
        ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart, ProductionDraft.Context.cfg,
          ProductionDraft.Context.cfgAt,
        ScopedPacketProducer.loopInside, ToCirc.mWidth, ToCirc.recordPitch,
        FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars,
        ScopedCalls.addIndex, ScopedCalls.mulIndex, loopOrdinal, loopPitch] at *
      all_goals qppm_reduce_closed_scalars
      all_goals omega
  )))

end FormalRV.QParamSpecPPM.GuardedProductionConditions
