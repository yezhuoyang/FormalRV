import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumConditions

/-! Expose only the local certificate interface, keeping the generated proof terms sealed. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumLayout

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation QromLocalQuantumDrafts QromLocalQuantumConditions

theorem front_layout (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    (front gs fuel dim D M ab mb ae p base st).out = (QromTargetSpine.prefixResult p.sigma base).1 ∧
    (front gs fuel dim D M ab mb ae p base st).lo env = mb + st.base.eval env ae ∧
    (front gs fuel dim D M ab mb ae p base st).hi env = mb + st.base.eval env ae + 63 ∧
    (front gs fuel dim D M ab mb ae p base st).guards env = [] ∧
    ((front gs fuel dim D M ab mb ae p base st).bounds env).error = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · qppm_kernel_rfl
  · qppm_kernel_rfl
  · change mb + st.base.eval env ae +
      3 * ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged (QromSourceSpine.front p)) = _
    rw [merged_front]
    qppm_kernel_rfl
  · qppm_kernel_rfl
  · qppm_kernel_rfl

theorem middle_layout (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    (middle gs fuel dim D M ab mb ae p base st).out = (QromTargetSpine.middleResult p.sigma base).1 ∧
    (middle gs fuel dim D M ab mb ae p base st).lo env = mb + st.base.eval env ae ∧
    (middle gs fuel dim D M ab mb ae p base st).hi env = mb + st.base.eval env ae + 9 ∧
    (middle gs fuel dim D M ab mb ae p base st).guards env = [] ∧
    ((middle gs fuel dim D M ab mb ae p base st).bounds env).error = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · qppm_kernel_rfl
  · qppm_kernel_rfl
  · change mb + st.base.eval env ae +
      3 * ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged (QromSourceSpine.middle p)) = _
    rw [merged_middle]
    qppm_kernel_rfl
  · qppm_kernel_rfl
  · qppm_kernel_rfl

#verify_clean front_layout
#verify_clean middle_layout

theorem suffix_layout (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv) :
    (suffix gs fuel dim D M ab mb ae p base st).out = (QromTargetSpine.suffixResult p.sigma base).1 ∧
    (suffix gs fuel dim D M ab mb ae p base st).lo env = mb + st.base.eval env ae ∧
    (suffix gs fuel dim D M ab mb ae p base st).hi env = mb + st.base.eval env ae + 45 ∧
    (suffix gs fuel dim D M ab mb ae p base st).guards env =
      [(QromSourceSpine.outcome p).eval env ae] ∧
    ((suffix gs fuel dim D M ab mb ae p base st).bounds env).error = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · qppm_kernel_rfl
  · qppm_kernel_rfl
  · qppm_expose_compiler_syntax
    simp only [suffixBody, correctionBody, associated, GuardedProductionDraft.targetAssociation,
      GuardedProductionDraft.seq, GuardedProductionDraft.cif, GuardedProductionDraft.of_plain,
      ProductionDraft.seq, ProductionDraft.run, ProductionDraft.normalize,
      ProductionDraft.printedMeasure, LocalGateMergeForms.merged_cx, LocalGateMergeForms.merged_h,
      LocalGateMergeForms.merged_x]
    simp [ScopedRunIntervals.recordStart, context, ProductionDraft.Context.cfg,
      ProductionDraft.Context.cfgAt,
      ScopedRunAllocation.preparationCount, PrimitiveRunAllocation.after, PrimitiveRotation.after,
      ScopedPrimitiveRotation.preparationCount, PrimitiveRotation.depth,
      FormalRV.QParamPPM.TInjectionPin.quarterCursor, FormalRV.QParamPPM.TInjectionPin.advance,
      cxRotsSym, hRotsSym, xRotsSym, nexpr_eval, Nat.add_assoc]
  · qppm_kernel_rfl
  · exact (suffix gs fuel dim D M ab mb ae p base st).error_zero (by qppm_kernel_rfl) env

#verify_clean suffix_layout

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumLayout
