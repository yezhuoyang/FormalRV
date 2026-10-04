import FormalRV.QParamSpecSys.Machine.MachineContract
import Mathlib.Tactic

/-!
Arithmetic justification for the existing integral bandwidth reservation. No timing or
resource interpreter is replaced. These rules relate explicit transferred work to the
reservation used by MachineContract, separating unrounded work/time requirements from the
sufficient integer reservation. They do not derive omitted factory traffic or burst buffering.
-/

namespace FormalRV.QParamSpecSys.MachineContract

/-- A positive operation window's reservation can carry all declared transfer units. -/
theorem ratePerUs_covers_work (units duration : Nat) (positive : 0 < duration) :
    units * 1000 ≤ duration * ratePerUs units duration := by
  have division := Nat.mod_add_div (units * 1000 + duration - 1) duration
  have remainder := Nat.mod_lt (units * 1000 + duration - 1) positive
  unfold ratePerUs
  omega

/-- The existing rounded rate is precisely the smallest sufficient integral reservation. -/
theorem ratePerUs_le_iff (units duration capacity : Nat) (positive : 0 < duration) :
    ratePerUs units duration ≤ capacity ↔ units * 1000 ≤ capacity * duration := by
  constructor
  · intro accepted
    have cover := ratePerUs_covers_work units duration positive
    have monotone := Nat.mul_le_mul_left duration accepted
    simpa only [Nat.mul_comm duration capacity] using cover.trans monotone
  · intro cover
    apply Nat.le_of_lt_succ
    unfold ratePerUs
    apply (Nat.div_lt_iff_lt_mul positive).2
    rw [Nat.succ_mul]
    omega

/-- Integral rounding adds less than one full unit per microsecond of window capacity. -/
theorem ratePerUs_rounding_overhead (units duration : Nat) (positive : 0 < duration) :
    units * 1000 ≤ duration * ratePerUs units duration ∧
      duration * ratePerUs units duration < units * 1000 + duration := by
  refine ⟨ratePerUs_covers_work units duration positive, ?_⟩
  have division := Nat.mod_add_div (units * 1000 + duration - 1) duration
  unfold ratePerUs
  omega

/-- The exact work/time ratio is retained as a rational inequality, without rounding down. -/
theorem ratePerUs_rational_bound (units duration capacity : Nat) (positive : 0 < duration) :
    ratePerUs units duration ≤ capacity ↔
      (units * 1000 : ℚ) / duration ≤ capacity := by
  rw [ratePerUs_le_iff units duration capacity positive]
  rw [div_le_iff₀ (by exact_mod_cast positive : (0 : ℚ) < duration)]
  exact_mod_cast (Iff.rfl : units * 1000 ≤ capacity * duration ↔
    units * 1000 ≤ capacity * duration)

/-- Zero transferred work never creates an artificial bandwidth reservation. -/
theorem ratePerUs_zero (duration : Nat) (positive : 0 < duration) :
    ratePerUs 0 duration = 0 := by
  have bound := (ratePerUs_le_iff 0 duration 0 positive).2 (by simp)
  omega

/-- Adding explicit traffic cannot make its required reservation smaller. -/
theorem ratePerUs_mono_units (left right duration : Nat) (positive : 0 < duration)
    (more : left ≤ right) : ratePerUs left duration ≤ ratePerUs right duration := by
  apply (ratePerUs_le_iff left duration _ positive).2
  have cover := ratePerUs_covers_work right duration positive
  exact (Nat.mul_le_mul_right 1000 more).trans (by simpa [Nat.mul_comm] using cover)

/-- A longer window can reuse a shorter window's sufficient integral bandwidth reservation. -/
theorem ratePerUs_antitone_duration (units short long : Nat) (positive : 0 < short)
    (longer : short ≤ long) : ratePerUs units long ≤ ratePerUs units short := by
  apply (ratePerUs_le_iff units long _ (positive.trans_le longer)).2
  have cover := ratePerUs_covers_work units short positive
  have growth := Nat.mul_le_mul_right (ratePerUs units short) longer
  exact cover.trans (by simpa [Nat.mul_comm] using growth)

#verify_clean ratePerUs_covers_work
#verify_clean ratePerUs_le_iff
#verify_clean ratePerUs_rounding_overhead
#verify_clean ratePerUs_rational_bound
#verify_clean ratePerUs_zero
#verify_clean ratePerUs_mono_units
#verify_clean ratePerUs_antitone_duration

end FormalRV.QParamSpecSys.MachineContract
