import FormalRV.QParamSpecPPM.ProductionSavedFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.ResourceAmplificationBounds

/-! Printed measurement after a truncated rotation on another data wire. The saved-program
producer derives a nonzero conservative bound, including measurement amplification. Concrete
negative checks reject changed axes, changed records and data/record aliasing. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedRegression

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ProductionDraft FormalRV.QParamSpecPPM.ProductionSavedFrontend
open scoped Matrix.Norms.L2Operator

def context (dim D : Nat) : Context :=
  ⟨[], [], [], Synthesis.truncate, 64, [], dim, D, D, .lit D, .lit D, .lit D⟩
def source : Circ := .seq (.Rz (.var "t") (.var "k")) (.measure (.var "q") (.var "r"))
def saved : QParamPPMAST := .app .nop (SingleZMeasurement.target (.var "q") (.var "r"))
def environment (t q r k : Nat) : VarEnv := [("t", t), ("q", q), ("r", r), ("k", k)]

noncomputable def generated (dim D : Nat) : Generated (context dim D) 2 source [] saved :=
  (build (context dim D) 2 source [] saved).get (by rfl)

theorem conditions (dim D t q r k : Nat) (ht : t < D) (hq : q < D)
    (hr : r < D) (hqr : r ≠ q) (hfit : D < dim) :
    (generated dim D).draft.conditions (environment t q r k) := by
  qppm_reduce_conditions
  repeat' first | apply And.intro | intro
  all_goals first | rfl | (solve | simp [environment, nexpr_eval] at * <;> omega)

theorem budget (dim D t q r k : Nat) :
    ((generated dim D).draft.bounds (environment t q r k)).error =
      ExactChannelBounds.factor (MeasurementCapsule.command dim q r) *
        RzTruncationPacket.error k := by
  change ExactChannelBounds.factor (MeasurementCapsule.command dim (0+q) r) *
    RzTruncationPacket.error k + 0*1 = _
  simp only [Nat.zero_add, zero_mul, add_zero]

theorem budget_upper (dim D t q r k : Nat) (hr : r < dim) :
    ((generated dim D).draft.bounds (environment t q r k)).error ≤
      2 * RzTruncationPacket.error k := by
  rw [budget]
  exact mul_le_mul_of_nonneg_right
    (ResourceAmplificationBounds.measuredX_factor_le_two dim q r hr)
    (le_of_lt (RzTruncationPacket.error_pos k))

theorem correct (dim D t q r k : Nat) (ht : t < D) (hq : q < D)
    (hr : r < D) (hqr : r ≠ q) (hfit : D < dim) :
    ∃ S actual : BaseCom dim,
      PendingCompiler.SourceAt [] 2 [] dim (environment t q r k) 0 source S ∧
      ScopedInterpretation.denote Synthesis.truncate [] 64 [] dim (.lit D) (.lit D) (.lit D)
        (environment t q r k) saved = some actual ∧
      ∃ J : DensityMat dim → DensityMat dim,
        Junk.ApproxLowersUpToJunkOn (RegionComposition.pool D D D) actual S J
          (2 * RzTruncationPacket.error k) := by
  obtain ⟨_, S, actual, hs, ha, J, hj⟩ := (generated dim D).correct (environment t q r k)
    (conditions dim D t q r k ht hq hr hqr hfit)
  refine ⟨S, actual, hs, ha, J, ?_⟩
  intro ρ hρ
  exact (hj ρ hρ).trans (mul_le_mul_of_nonneg_right
    (budget_upper dim D t q r k (hr.trans hfit)) (norm_nonneg ρ))

noncomputable def wrongAxis : Generated (context 4 3) 1
    (.measure (.var "q") (.var "r")) []
    (.measP [⟨.var "q", .x, .q⟩] ⟨.var "r", .c⟩) :=
  (build (context 4 3) 1 (.measure (.var "q") (.var "r")) []
    (.measP [⟨.var "q", .x, .q⟩] ⟨.var "r", .c⟩)).get (by rfl)

noncomputable def wrongRecord : Generated (context 4 3) 1
    (.measure (.var "q") (.var "r")) [] (SingleZMeasurement.target (.var "q") (.lit 0)) :=
  (build (context 4 3) 1 (.measure (.var "q") (.var "r")) []
    (SingleZMeasurement.target (.var "q") (.lit 0))).get (by rfl)

theorem wrong_axis_rejected : ¬ wrongAxis.draft.conditions (environment 0 1 2 7) := by
  intro h
  qppm_reduce_conditions at h
  simp_all

theorem wrong_record_rejected : ¬ wrongRecord.draft.conditions (environment 0 1 2 7) := by
  intro h
  qppm_reduce_conditions at h
  simp_all

theorem alias_rejected : ¬ (generated 4 3).draft.conditions (environment 0 1 1 7) := by
  intro h
  qppm_reduce_conditions at h
  simp_all [environment, nexpr_eval]

theorem nonvacuous : (generated 4 3).draft.conditions (environment 0 1 2 7) ∧
    0 < 2 * RzTruncationPacket.error 7 := by
  refine ⟨conditions 4 3 0 1 2 7 (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  exact mul_pos (by norm_num) (RzTruncationPacket.error_pos 7)

#verify_clean generated
#verify_clean conditions
#verify_clean budget
#verify_clean budget_upper
#verify_clean correct
#verify_clean wrong_axis_rejected
#verify_clean wrong_record_rejected
#verify_clean alias_rejected
#verify_clean nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedPrintedRegression
