import FormalRV.Compile.System.Physical.EncoderMaintenance
import FormalRV.PauliRotation.Semantics.BasisAction

/-! All single-wire positive Z constraints characterize the zero density, at arbitrary arena
width. No positivity or input normalization is assumed; the surviving scalar is the trace. -/
namespace FormalRV.Compile.SystemZeroSpace

set_option autoImplicit false

open Matrix FormalRV.PauliRotation PreparationExecution

noncomputable def Z {width : Nat} (q : Fin width) := axisMat width [⟨q.val, .z⟩]

theorem nonzero_bit {width : Nat} (i : Fin (2 ^ width)) (nonzero : i ≠ 0) :
    ∃ q : Fin width, i.val.testBit q.val = true := by
  have hval : i.val ≠ 0 := fun h ↦ nonzero (Fin.ext h)
  obtain ⟨q, bit⟩ := Nat.exists_testBit_of_ne_zero hval
  have bound : q < width := by
    by_contra outside
    have powers : 2 ^ width ≤ 2 ^ q := by
      exact Nat.pow_le_pow_right (by omega) (Nat.le_of_not_gt outside)
    have zero := Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt powers)
    simp [bit] at zero
  exact ⟨⟨q, bound⟩, bit⟩

theorem left_entry {width : Nat} (q : Fin width)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (i j : Fin (2 ^ width)) :
    (Z q * ρ) i j = (if i.val.testBit q.val then (-1 : ℂ) else 1) * ρ i j := by
  rw [Z, axisMat_single_z_diag width q.val q.isLt, Matrix.diagonal_mul]

theorem right_entry {width : Nat} (q : Fin width)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (i j : Fin (2 ^ width)) :
    (ρ * Z q) i j = ρ i j * (if j.val.testBit q.val then (-1 : ℂ) else 1) := by
  rw [Z, axisMat_single_z_diag width q.val q.isLt, Matrix.mul_diagonal]

theorem off_zero {width : Nat} (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (left : ∀ q : Fin width, Z q * ρ = ρ) (right : ∀ q : Fin width, ρ * Z q = ρ)
    (i j : Fin (2 ^ width)) (outside : i ≠ 0 ∨ j ≠ 0) : ρ i j = 0 := by
  rcases outside with hi | hj
  · obtain ⟨q, bit⟩ := nonzero_bit i hi
    have h := congrFun (congrFun (left q) i) j
    simp only [left_entry, bit, ite_true, neg_one_mul] at h
    linear_combination (-1 / 2 : ℂ) * h
  · obtain ⟨q, bit⟩ := nonzero_bit j hj
    have h := congrFun (congrFun (right q) i) j
    simp only [right_entry, bit, ite_true, mul_neg_one] at h
    linear_combination (-1 / 2 : ℂ) * h

theorem supported_at_zero {width : Nat}
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (left : ∀ q : Fin width, Z q * ρ = ρ) (right : ∀ q : Fin width, ρ * Z q = ρ) :
    ρ = ρ 0 0 • pureDensity (EncoderZeroState.state width) := by
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst i; subst j; simp [pureDensity, EncoderZeroState.state, Pi.single_apply]
  · have h := off_zero ρ left right i j (Or.inr hj)
    simpa [pureDensity, EncoderZeroState.state, Pi.single_apply, hi, hj] using h
  · have h := off_zero ρ left right i j (Or.inl hi)
    simpa [pureDensity, EncoderZeroState.state, Pi.single_apply, hi, hj] using h
  · have h := off_zero ρ left right i j (Or.inl hi)
    simpa [pureDensity, EncoderZeroState.state, Pi.single_apply, hi, hj] using h

theorem characterized {width : Nat} (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (left : ∀ q : Fin width, Z q * ρ = ρ) (right : ∀ q : Fin width, ρ * Z q = ρ) :
    ρ = Matrix.trace ρ • pureDensity (EncoderZeroState.state width) := by
  have representation := supported_at_zero ρ left right
  have mass := congrArg Matrix.trace representation
  have normalized : trace (pureDensity (EncoderZeroState.state width)) = 1 :=
    EncoderMaintenance.pure_trace _ (EncoderZeroState.normalized width)
  simp only [Matrix.trace_smul, normalized, smul_eq_mul, mul_one] at mass
  rw [mass]
  exact representation

#verify_clean nonzero_bit
#verify_clean left_entry
#verify_clean right_entry
#verify_clean off_zero
#verify_clean supported_at_zero
#verify_clean characterized

end FormalRV.Compile.SystemZeroSpace
