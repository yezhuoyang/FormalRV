import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumDraft
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromLocalQuantumConditions

/-! Scalar conditions for the table-selected CX; the table values remain arbitrary. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumConditions

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters ContextualAllocation QromLocalQuantumDrafts QromLeafQuantumDraft

theorem branch_conditions (gs : GadgetEnv) (fuel dim D M ab mb : Nat) (ae : ArrEnv)
    (p : Parameters) (base : GExpr) (st : Cursor) (env : VarEnv)
    (hc : p.ctl.1.eval env ae < D)
    (ht : (QromSourceLeaf.wire p).eval env ae < D)
    (hct : p.ctl.1.eval env ae ≠ (QromSourceLeaf.wire p).eval env ae)
    (hda : D ≤ ab + base.eval env ae)
    (har : ab + base.eval env ae + 3 ≤ mb + st.base.eval env ae)
    (hrm : mb + st.base.eval env ae + 9 ≤ M) (hdim : M < dim) :
    (branch gs fuel dim D M ab mb ae p base st).conditions env := by
  qppm_split_closed
  all_goals try simp only [branchBody, ProductionDraft.run, ProductionDraft.normalize,
    ProductionDraft.skip, GuardedProductionDraft.of_plain, GuardedProductionDraft.ite,
    ScopedCheckedRun.target, ScopedCheckedRunIntervals.backendCheck, LocalGateMergeForms.merged_cx]
  all_goals try qppm_kernel_rfl
  all_goals try simp [RunCertificateProducer.check, context, ProductionDraft.Context.cfg,
    ProductionDraft.Context.cfgAt,
    ScopedRunIntervals.recordStart, ScopedRunIntervals.ancStart, FormalRV.QParam.depth,
    ScopedRunAllocation.preparationCount, cxRotsSym, ScopedPrimitiveRotation.preparationCount,
    PrimitiveRotation.depth, PrimitiveRunAllocation.after, PrimitiveRotation.after,
    FormalRV.QParamPPM.TInjectionPin.quarterCursor, FormalRV.QParamPPM.TInjectionPin.advance,
    nexpr_eval] at *
  all_goals try omega

#verify_clean branch_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromLeafQuantumConditions
