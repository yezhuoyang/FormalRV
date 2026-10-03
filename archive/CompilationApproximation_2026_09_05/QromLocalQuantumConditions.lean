import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumDrafts
import FormalRV.QParamSpecPPM.LocalGateMergeForms

/-! Scalar admission for the actual saved local Lookup blocks. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumConditions

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation QromLocalQuantumDrafts

theorem merged_middle (p : Parameters) :
    ScopedCheckedRun.merged (QromSourceSpine.middle p) =
      cxRotsSym p.ctl.1 (QromSourceSpine.scratch p) := by
  rw [QromSourceSpine.middle_pin]
  exact CXCompilerCertificate.merge_cx _ _ _

theorem middle_conditions (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv)
    (hc : p.ctl.1.eval env ae < D)
    (ht : (QromSourceSpine.scratch p).eval env ae < D)
    (hct : p.ctl.1.eval env ae ≠ (QromSourceSpine.scratch p).eval env ae)
    (hda : D ≤ ab + base.eval env ae)
    (har : ab + base.eval env ae + 3 ≤ mb + st.base.eval env ae)
    (hrm : mb + st.base.eval env ae + 9 ≤ M) (hdim : M < dim) :
    (middle gs fuel dim D M ab mb ae p base st).conditions env := by
  qppm_split_closed
  all_goals try simp only [ProductionDraft.run, ProductionDraft.normalize,
    GuardedProductionDraft.of_plain, terminated, ProductionDraft.targetAssociation,
    ScopedCheckedRun.target,
    ScopedCheckedRunIntervals.backendCheck, merged_middle]
  all_goals try qppm_kernel_rfl
  all_goals try simp [QromSourceSpine.middle_pin, QromSourceSpine.scratch,
    RunCertificateProducer.check, context, nexpr_eval, ProductionDraft.Context.cfg,
      ProductionDraft.Context.cfgAt,
    ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart, FormalRV.QParam.depth,
    ScopedRunAllocation.preparationCount, cxRotsSym, ScopedPrimitiveRotation.preparationCount,
    PrimitiveRotation.depth] at *
  all_goals try omega

theorem merged_front (p : Parameters) :
    ScopedCheckedRun.merged (QromSourceSpine.front p) =
      LocalGateMergeForms.ccx p.ctl.1 (QromSourceSpine.address p)
        (QromSourceSpine.scratch p) := by
  rw [QromSourceSpine.front_pin]
  exact LocalGateMergeForms.merged_ccx _ _ _

theorem front_conditions (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv)
    (hc : p.ctl.1.eval env ae < D)
    (ha : (QromSourceSpine.address p).eval env ae < D)
    (ht : (QromSourceSpine.scratch p).eval env ae < D)
    (hca : p.ctl.1.eval env ae ≠ (QromSourceSpine.address p).eval env ae)
    (hct : p.ctl.1.eval env ae ≠ (QromSourceSpine.scratch p).eval env ae)
    (hat : (QromSourceSpine.address p).eval env ae ≠ (QromSourceSpine.scratch p).eval env ae)
    (hda : D ≤ ab + base.eval env ae)
    (har : ab + base.eval env ae + 21 ≤ mb + st.base.eval env ae)
    (hrm : mb + st.base.eval env ae + 63 ≤ M) (hdim : M < dim) :
    (front gs fuel dim D M ab mb ae p base st).conditions env := by
  qppm_split_closed
  all_goals try simp only [ProductionDraft.run, ProductionDraft.normalize,
    GuardedProductionDraft.of_plain, terminated, ProductionDraft.targetAssociation,
    ScopedCheckedRun.target, ScopedCheckedRunIntervals.backendCheck, merged_front]
  all_goals try qppm_kernel_rfl
  all_goals try simp [QromSourceSpine.front_pin, QromSourceSpine.address, QromSourceSpine.scratch,
    RunCertificateProducer.check, context, nexpr_eval, ProductionDraft.Context.cfg,
      ProductionDraft.Context.cfgAt,
    ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart, FormalRV.QParam.depth,
    ScopedRunAllocation.preparationCount, LocalGateMergeForms.ccx, cczRotsSym,
    ScopedPrimitiveRotation.preparationCount, PrimitiveRotation.depth] at *
  all_goals try omega

#verify_clean merged_middle
#verify_clean middle_conditions
#verify_clean merged_front
#verify_clean front_conditions

theorem suffix_conditions (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv)
    (hc : p.ctl.1.eval env ae < (QromSourceSpine.outcome p).eval env ae)
    (ha : (QromSourceSpine.address p).eval env ae < (QromSourceSpine.outcome p).eval env ae)
    (ht : (QromSourceSpine.scratch p).eval env ae < (QromSourceSpine.outcome p).eval env ae)
    (hr : (QromSourceSpine.outcome p).eval env ae < D)
    (hca : p.ctl.1.eval env ae ≠ (QromSourceSpine.address p).eval env ae)
    (hct : p.ctl.1.eval env ae ≠ (QromSourceSpine.scratch p).eval env ae)
    (hda : D ≤ ab + base.eval env ae)
    (har : ab + base.eval env ae + 15 ≤ mb + st.base.eval env ae)
    (hrm : mb + st.base.eval env ae + 45 ≤ M) (hdim : M < dim) :
    (suffix gs fuel dim D M ab mb ae p base st).conditions env := by
  qppm_split_closed
  all_goals try (apply ClosedProductionConditions.readsOnly_of_empty; qppm_kernel_rfl)
  all_goals try apply SourceReadOnlyRun.checked
  all_goals try simp only [ProductionDraft.run, ProductionDraft.normalize, ProductionDraft.seq,
    GuardedProductionDraft.of_plain, ProductionDraft.printedMeasure,
    suffixBody, correctionBody, associated,
    GuardedProductionDraft.normalize,
    GuardedProductionDraft.seq, GuardedProductionDraft.cif,
    ScopedCheckedRun.target, ScopedCheckedRunIntervals.backendCheck,
    LocalGateMergeForms.merged_cx, LocalGateMergeForms.merged_h, LocalGateMergeForms.merged_x]
  all_goals try qppm_kernel_rfl
  all_goals try simp [context, ProductionDraft.Context.cfg, ProductionDraft.Context.cfgAt,
    QromSourceSpine.correction, QromSourceSpine.address, QromSourceSpine.scratch,
    QromSourceSpine.outcome, RunCertificateProducer.check, nexpr_eval,
    ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart, FormalRV.QParam.depth,
    ClosedScopeSpine.advance_eval, ScopedRunAllocation.preparationCount, cxRotsSym, hRotsSym,
    xRotsSym, ScopedPrimitiveRotation.preparationCount, PrimitiveRotation.depth,
    PrimitiveRunAllocation.after, FormalRV.QParamPPM.TInjectionPin.quarterCursor,
    PrimitiveRotation.after, FormalRV.QParamPPM.TInjectionPin.advance] at *
  all_goals try omega

#verify_clean suffix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumConditions
