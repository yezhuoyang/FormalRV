import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedRetainedFrames
import FormalRV.QParamSpecPPM.ResourceAmplificationBounds

/-! Nonzero compiler error before a saved reset, and mutations of its retained correction.
The error bound is propagated through both measurements; omitting the local frame cannot
silently pass the producer's actual allocation check. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.RetainedFrameRegression

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionSavedFrontend
open GeneratedRetainedFrames (context)
open scoped Matrix.Norms.L2Operator

def resetSource : Circ :=
  .seq (.measure (.var "q") (.var "r")) (.cif (.var "r") (.X (.var "q")))
def resetTarget : QParamPPMAST :=
  .app (SingleZMeasurement.target (.var "q") (.var "r"))
    (.cond ⟨.var "r", .c⟩ (.frameP [⟨.var "q", .x, .q⟩]))
def source : Circ := .seq (.Rz (.var "t") (.var "k")) resetSource
def saved : QParamPPMAST := .app .nop resetTarget
def environment (t q r k : Nat) : VarEnv := [("t", t), ("q", q), ("r", r), ("k", k)]

noncomputable def generated (dim D : Nat) : Generated (context dim D) 4 source [] saved :=
  (build (context dim D) 4 source [] saved).get (by rfl)

theorem conditions (dim D t q r k : Nat) (ht : t < D) (hq : q < D)
    (hr : r < D) (hqr : r ≠ q) (hfit : D < dim) :
    (generated dim D).draft.conditions (environment t q r k) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first | rfl | (solve | simp [environment, nexpr_eval] at * <;> omega)

theorem budget (dim D t q r k : Nat) :
    ((generated dim D).draft.bounds (environment t q r k)).error =
      (ExactChannelBounds.factor (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip : BaseCom dim) *
        ExactChannelBounds.factor (MeasurementCapsule.command dim q r)) *
          RzTruncationPacket.error k := by
  change (ExactChannelBounds.factor
    (Com.meas r (Com.embedU (BaseUCom.X (0+q))) Com.cskip : BaseCom dim) *
    ExactChannelBounds.factor (MeasurementCapsule.command dim (0+q) r)) *
    RzTruncationPacket.error k + (_ * 0 + 0 * _) * 1 = _
  simp only [Nat.zero_add, zero_mul, mul_zero, add_zero]

theorem budget_upper (dim D t q r k : Nat) (hq : q < dim) (hr : r < dim) :
    ((generated dim D).draft.bounds (environment t q r k)).error ≤
      4 * RzTruncationPacket.error k := by
  rw [budget]
  apply mul_le_mul_of_nonneg_right _ (le_of_lt (RzTruncationPacket.error_pos k))
  have hc := ResourceAmplificationBounds.measuredX_factor_le_two dim r q hq
  have hm := ResourceAmplificationBounds.measuredX_factor_le_two dim q r hr
  exact (mul_le_mul hc hm
    (ExactChannelBounds.factor_nonneg (MeasurementCapsule.command dim q r))
    (by norm_num)).trans (by norm_num)

theorem correct (dim D t q r k : Nat) (ht : t < D) (hq : q < D)
    (hr : r < D) (hqr : r ≠ q) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 4 [] dim (environment t q r k) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D) (.lit D)
        (environment t q r k) saved = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J
          (4 * RzTruncationPacket.error k) := by
  obtain ⟨_, S, actual, hs, ha, J, hj⟩ := (generated dim D).correct _
    (conditions dim D t q r k ht hq hr hqr hfit)
  refine ⟨S, actual, hs, ha, J, ?_⟩
  intro ρ hρ
  exact (hj ρ hρ).trans (mul_le_mul_of_nonneg_right
    (budget_upper dim D t q r k (hq.trans hfit) (hr.trans hfit)) (norm_nonneg ρ))

noncomputable def wrongControl : Generated (context 4 3) 2
    (.cif (.var "r") (.X (.var "q"))) []
    (.cond ⟨.lit 0, .c⟩ (.frameP [⟨.var "q", .x, .q⟩])) :=
  (build (context 4 3) 2 (.cif (.var "r") (.X (.var "q"))) []
    (.cond ⟨.lit 0, .c⟩ (.frameP [⟨.var "q", .x, .q⟩]))).get (by rfl)

noncomputable def wrongFrame : Generated (context 4 3) 2
    (.cif (.var "r") (.X (.var "q"))) []
    (.cond ⟨.var "r", .c⟩ (.frameP [⟨.var "q", .z, .q⟩])) :=
  (build (context 4 3) 2 (.cif (.var "r") (.X (.var "q"))) []
    (.cond ⟨.var "r", .c⟩ (.frameP [⟨.var "q", .z, .q⟩]))).get (by rfl)

noncomputable def missingFrame : Generated (context 4 3) 2
    (.cif (.var "r") (.X (.var "q"))) [] .nop :=
  (build (context 4 3) 2 (.cif (.var "r") (.X (.var "q"))) [] .nop).get (by rfl)

theorem wrong_control_rejected : ¬ wrongControl.draft.conditions (environment 0 1 2 7) := by
  intro h
  qppm_reduce_conditions at h
  simp_all

theorem wrong_frame_rejected : ¬ wrongFrame.draft.conditions (environment 0 1 2 7) := by
  intro h
  qppm_reduce_conditions at h
  simp_all

theorem missing_frame_rejected : ¬ missingFrame.draft.conditions (environment 0 1 2 7) := by
  intro h
  qppm_reduce_conditions at h
  simp_all

theorem nonvacuous : (generated 4 3).draft.conditions (environment 0 1 2 7) ∧
    0 < 4 * RzTruncationPacket.error 7 :=
  ⟨conditions 4 3 0 1 2 7 (by omega) (by omega) (by omega) (by omega) (by omega),
    mul_pos (by norm_num) (RzTruncationPacket.error_pos 7)⟩

#verify_clean generated
#verify_clean conditions
#verify_clean budget
#verify_clean budget_upper
#verify_clean correct
#verify_clean wrongControl
#verify_clean wrongFrame
#verify_clean missingFrame
#verify_clean wrong_control_rejected
#verify_clean wrong_frame_rejected
#verify_clean missing_frame_rejected
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.RetainedFrameRegression
