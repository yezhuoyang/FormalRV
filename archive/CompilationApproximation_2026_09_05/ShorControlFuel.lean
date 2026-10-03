import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlColumns

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlFuel
open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend

theorem grounded : FormalRV.QParam.groundAfter shGadgetsCtl 71 shProgCtrlFree = true := by
  qppm_kernel_rfl

theorem source_at_71 (fuel dim : Nat) (env : VarEnv) (T : BaseCom dim) (hf : 71 ≤ fuel)
    (h : PendingCompiler.SourceAt shGadgetsCtl fuel [] dim env 0 shProgCtrlFree T) :
    PendingCompiler.SourceAt shGadgetsCtl 71 [] dim env 0 shProgCtrlFree T := by
  unfold PendingCompiler.SourceAt at h ⊢
  rw [FormalRV.QParam.elab_ge_of_groundAfter shGadgetsCtl [] 71 env shProgCtrlFree grounded hf]
    at h
  exact h

#verify_clean grounded
#verify_clean source_at_71
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlFuel
