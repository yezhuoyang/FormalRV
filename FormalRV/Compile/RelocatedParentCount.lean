import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
import FormalRV.Verifier.ProofGate

/-! Address translation preserves the number of distinct extraction parents.
These arithmetic laws justify the common-offset cancellation used by the resource
admission comparison. They do not certify every OCaml normalization branch. -/
namespace FormalRV.Compile.RelocatedParentCount
set_option autoImplicit false

/-- Common offsets can be cancelled inside natural, truncated subtraction. -/
theorem difference (base x y : Nat) : (base + x) - (base + y) = x - y := by
  omega

def distinct (x y : Nat) : Nat := 1 - (1 - (x - y + (y - x)))

theorem distinct_eq (x y : Nat) : distinct x y = if x = y then 0 else 1 := by
  unfold distinct
  split <;> omega

theorem translated (base x y : Nat) : distinct (base + x) (base + y) = distinct x y := by
  simp only [distinct, difference]

/-- Exactly the parent-count shapes in the GE2021 source and R2 extraction request.
The two fixed parents belong to different families; the two data factors can alias. -/
theorem ge2021_count (base ctrl add i rounds checks : Nat) :
    (1 + distinct (base + ctrl) (base + add + i) + 1) * (rounds * checks) =
      (distinct (add + i) ctrl + 2) * (rounds * checks) := by
  rw [Nat.add_assoc base add i, translated]
  have symmetric : distinct ctrl (add + i) = distinct (add + i) ctrl := by
    simp only [distinct, Nat.add_comm]
  rw [symmetric]
  congr 1
  omega

theorem ge2021_width (origin base ctrl add i : Nat) :
    (origin + (distinct (add + i) ctrl + 2) * 19656) - origin =
      (1 + distinct (base + ctrl) (base + add + i) + 1) * 19656 := by
  simpa using (ge2021_count base ctrl add i 27 728).symm

#verify_clean difference
#verify_clean distinct
#verify_clean distinct_eq
#verify_clean translated
#verify_clean ge2021_count
#verify_clean ge2021_width
end FormalRV.Compile.RelocatedParentCount
