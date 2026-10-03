import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumConditions

/-! Parametric record and ancilla positions for the saved Lookup leaf loop. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumLayout

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation QromLocalQuantumDrafts QromLeafQuantumDraft

theorem eval_cons (e : GExpr) (h : closedE e = true) (v : String) (k : Nat)
    (env : VarEnv) (ae : ArrEnv) : e.eval ((v,k)::env) ae = e.eval env ae :=
  (closedE_eval e h ((v,k)::env) ae).trans (closedE_eval e h env ae).symm

theorem site_eval (base : GExpr) (hb : closedE base = true) (k : Nat)
    (env : VarEnv) (ae : ArrEnv) :
    (QromTargetOutput.leafInside base).eval (("j",k)::env) ae = base.eval env ae + 3*k := by
  simp [QromTargetOutput.leafInside, ScopedCalls.addIndex_eval, ScopedCalls.mulIndex_eval,
    loopOrdinal, nexpr_eval, eval_cons base hb, Nat.mul_comm]

theorem inside_eval (p : Parameters) (base : GExpr) (st : Cursor)
    (hs : closedE st.base = true) (k : Nat) (env : VarEnv) (ae : ArrEnv) :
    (inside p base st).base.eval (("j",k)::env) ae = st.base.eval env ae + 9*k := by
  qppm_expose_compiler_syntax
  simp [inside, ScopedPacketProducer.loopInside, ToCirc.recordPitch,
    FormalRV.QParam.ExprBounds.upperBound, ToCirc.mWidth, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval,
    eval_cons st.base hs, Nat.mul_comm]

theorem branch_layout (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    (branch gs fuel dim D M ab mb ae p base st).out = (leafResult p base).1 ∧
    (branch gs fuel dim D M ab mb ae p base st).lo env = mb + st.base.eval env ae ∧
    (branch gs fuel dim D M ab mb ae p base st).hi env = mb + st.base.eval env ae + 9 ∧
    (branch gs fuel dim D M ab mb ae p base st).guards env = [] ∧
    ((branch gs fuel dim D M ab mb ae p base st).bounds env).error = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · qppm_kernel_rfl
  · qppm_kernel_rfl
  · qppm_expose_compiler_syntax
    simp [branchBody, ProductionDraft.skip, ProductionDraft.run, ProductionDraft.normalize,
      GuardedProductionDraft.ite, GuardedProductionDraft.of_plain,
      LocalGateMergeForms.merged_cx, ScopedRunIntervals.recordStart,
      context, ProductionDraft.Context.cfg,
        ProductionDraft.Context.cfgAt, PrimitiveRunAllocation.after,
      PrimitiveRotation.after, PrimitiveRotation.depth, cxRotsSym,
      FormalRV.QParamPPM.TInjectionPin.quarterCursor, FormalRV.QParamPPM.TInjectionPin.advance,
      nexpr_eval, Nat.add_assoc]
  · change (if (QromSourceLeaf.guard p).eval env ae then [] else []) = ([] : List Nat)
    split <;> rfl
  · exact (branch gs fuel dim D M ab mb ae p base st).error_zero (by qppm_kernel_rfl) env

#verify_clean eval_cons
#verify_clean site_eval
#verify_clean inside_eval
#verify_clean branch_layout

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumLayout
