import FormalRV.QParamSpecPPM.GuardedProductionConditions
import FormalRV.QParamSpecPPM.KernelSyntax
import FormalRV.QParamSpecPPM.SourceReadOnlyRun
import FormalRV.QParamSpecPPM.CompilerSyntaxReduction

/-! Discharge large syntax comparisons before simplifying arithmetic. Syntax equalities are
checked and cached by the kernel; scalar checks reuse the existing guarded condition solver. -/

namespace FormalRV.QParamSpecPPM.ClosedProductionConditions

open Lean Meta Elab Tactic
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

theorem readsOnly_of_empty {dim : Nat} (guards : List Nat)
    (C : FormalRV.Framework.BaseCom dim) (h : guards = []) :
    GuardedRegionComposition.ReadsOnly guards C := by
  subst guards
  intro r hr
  cases hr

private partial def splitKernel (type : Expr) : TacticM (Expr × List MVarId) := do
  let type ← instantiateMVars type
  if type.hasMVar then throwError "unresolved metavariable in closed conditions"
  if type.getAppFn.isConstOf ``GuardedRegionComposition.ReadsOnly ||
      type.getAppFn.isConstOf ``ClassicalRead.ReadOnly then
    let h ← mkFreshExprMVar type .syntheticOpaque
    return (h, [h.mvarId!])
  let .ok t := Kernel.whnf (← getEnv) (← getLCtx) type
    | throwError "kernel could not reduce closed conditions"
  if t.getAppFn.isConstOf ``ScopedCheckedRunLoops.Bounds then
    let h ← mkFreshExprMVar t .syntheticOpaque
    let fields ← h.mvarId!.apply (mkConst ``ScopedCheckedRunLoops.Bounds.mk)
    let goals ← fields.mapM fun g => do
      let (proof, goals) ← splitKernel (← g.getType)
      g.assign proof
      return goals
    return (← instantiateMVars h, goals.flatten)
  else if t.isAppOfArity ``And 2 then
    let a := t.getAppArgs[0]!
    let b := t.getAppArgs[1]!
    let (ha, ga) ← splitKernel a
    let (hb, gb) ← splitKernel b
    return (mkApp4 (mkConst ``And.intro) a b ha hb, ga ++ gb)
  else if t.isConstOf ``True then
    return (mkConst ``True.intro, [])
  else if let .forallE name domain body info := t then
    withLocalDecl name info domain fun x => do
      let (h, gs) ← splitKernel (body.instantiate1 x)
      return (← mkLambdaFVars #[x] h, gs)
  else
    let h ← mkFreshExprMVar t .syntheticOpaque
    return (h, [h.mvarId!])

elab "qppm_split_closed" : tactic => withMainContext do
  let g ← getMainGoal
  let (h, gs) ← splitKernel (← g.getType)
  g.assign h
  replaceMainGoal gs

/-- Literal reads can be checked directly, including a control below the target qubit.
Finish the entire read-only goal before using the stronger prefix-bound fallback. -/
elab "qppm_solve_closed_readonly" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  unless t.getAppFn.isConstOf ``GuardedRegionComposition.ReadsOnly ||
      t.getAppFn.isConstOf ``ClassicalRead.ReadOnly do
    throwError "expected a read-only condition"
  evalTactic (← `(tactic| (
    simp [GuardedRegionComposition.ReadsOnly, ClassicalRead.ReadOnly,
      ScopedProductionCore.sourceCommand, FormalRV.QParam.elabAt, Circ.toBaseCom,
      Circ.instantiate, nexpr_eval, FormalRV.Framework.BaseUCom.is_fresh,
      FormalRV.Framework.BaseUCom.H, FormalRV.Framework.BaseUCom.Rz]
    done)))

/-- Expose scalar obligations and leave nonlinear or quantified placement facts available
for the caller's arithmetic proof. Every remaining goal must still be discharged. -/
elab "qppm_prepare_closed" "[" defs:ident,* "]" : tactic => do
  let userDefs := defs.getElems
  evalTactic (← `(tactic| (
      qppm_split_closed
      all_goals try exact ScopedCheckedRunLoops.BodySyntax.original
      all_goals try (apply ScopedCheckedRunLoops.BodySyntax.normalized; qppm_kernel_rfl)
      all_goals try (apply readsOnly_of_empty; qppm_kernel_rfl)
      qppm_expose_compiler_syntax
      all_goals try qppm_solve_closed_readonly
      all_goals try apply SourceReadOnlyRun.checked
      all_goals try qppm_kernel_rfl
      all_goals try simp [$[$userDefs:ident],*, nexpr_eval, ProductionDraft.Context.cfg,
        ProductionDraft.Context.cfgAt,
        ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart,
        ScopedPacketProducer.loopInside, ScopedCheckedRunLoops.inside,
        ToCirc.mWidth, ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound,
        FormalRV.Symbolic.NExpr.freeVars, RunCertificateProducer.check, GuardedProductionDraft.of_plain,
        ScopedCalls.addIndex, ScopedCalls.mulIndex, loopOrdinal, loopPitch] at *
      qppm_expose_compiler_syntax
      all_goals try qppm_kernel_rfl
      all_goals try simp [ScopedRunAllocation.preparationCount, ScopedCheckedRun.merged,
        ProductionDraft.run, ProductionDraft.rz, ProductionDraft.normalize, ProductionDraft.printedMeasure,
        GuardedProductionDraft.seq,
        GuardedProductionDraft.of_plain, GuardedProductionDraft.cif,
        GuardedProductionDraft.targetAssociation, nexpr_eval, $[$userDefs:ident],*,
        ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart, ProductionDraft.Context.cfg,
          ProductionDraft.Context.cfgAt,
        ScopedPacketProducer.loopInside, ScopedCheckedRunLoops.inside,
        ToCirc.mWidth, ToCirc.recordPitch,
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
        ScopedPacketProducer.loopInside, ScopedCheckedRunLoops.inside,
        ToCirc.mWidth, ToCirc.recordPitch,
        FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars,
        ScopedCalls.addIndex, ScopedCalls.mulIndex, loopOrdinal, loopPitch] at *
      all_goals qppm_reduce_closed_scalars
      all_goals try simp (disch := omega) only [Nat.mod_eq_of_lt] at *
      all_goals try omega
  )))

/-- Separate allocator syntax from scalar arithmetic. Client definitions expose the
parameter environment and placement; closed counts and flags are reduced once. -/
elab "qppm_solve_closed" "[" defs:ident,* "]" : tactic => do
  let userDefs := defs.getElems
  evalTactic (← `(tactic| (
    qppm_prepare_closed [$[$userDefs:ident],*]
    all_goals omega
  )))

#verify_clean readsOnly_of_empty

end FormalRV.QParamSpecPPM.ClosedProductionConditions

