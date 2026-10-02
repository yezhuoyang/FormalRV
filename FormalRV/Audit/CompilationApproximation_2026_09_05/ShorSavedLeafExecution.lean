import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedLeafConditions

/-! Saved-syntax certificates for the two exact outer Shor callees. The normalized library
is resolved before the body builder runs, so these certify the printed measurement spelling
and sequence association. The multiplication and QFT calls require their own certificates. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedLeafExecution

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)
open ShorLocalCallees ShorPrintedReadout

theorem readout_bounds (dim D R M n base rec cb : Nat) :
    (readout dim D R M).draft.bounds (readoutParameters n base rec cb) =
      ScopedProductionCore.Bounds.exact := by
  have hs : (readout dim D R M).draft.bounds (readoutParameters n base rec cb) =
      ScopedProductionCore.Bounds.loop (fun _ ↦ ScopedProductionCore.Bounds.exact) (n - 0) := by
    qppm_kernel_rfl
  rw [hs]
  exact ScopedProductionCore.Bounds.loop_exact _ _ (fun _ ↦ rfl)

theorem readout_error (dim D R M : Nat) (env : VarEnv) :
    ((readout dim D R M).draft.bounds env).error = 0 :=
  (readout dim D R M).draft.error_zero (by qppm_kernel_rfl) env

theorem readout_correct (dim D R M n base rec cb : Nat)
    (hdata : base + n ≤ rec) (hsep : rec + n ≤ cb) (hcb : cb + n ≤ D)
    (hanc : D ≤ R) (hrec : R ≤ M) (hfit : M < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt shGadgetsCtl 9 [] dim
        (readoutParameters n base rec cb) 0 readoutCall S ∧
      ScopedInterpretation.denote Synthesis.truncate printedRawGs 128 [] dim
        (.lit D) (.lit R) (.lit M) (readoutParameters n base rec cb)
        readoutTarget = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn
          (RegionComposition.pool M
            ((readout dim D R M).draft.lo (readoutParameters n base rec cb))
            ((readout dim D R M).draft.hi (readoutParameters n base rec cb))) actual S J 0 := by
  obtain ⟨_, S, actual, hs, ht, J, hj⟩ := (readout dim D R M).correct
    (readoutParameters n base rec cb)
    (readout_conditions dim D R M n base rec cb hdata hsep hcb hanc hrec hfit)
  exact ⟨S, actual, hs, ht, J, by simpa only [readout_error] using hj⟩

#verify_clean readout_bounds
#verify_clean readout_error
#verify_clean readout_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSavedLeafExecution
