import FormalRV.Compile.System.Physical.SignedEncoderTableau

/-!
# Zero-state acceptance rule for signed encoder validation

This module gives the final acceptance rule of backwards signed encoder validation. The rule `ready`
accepts positive I/Z rows, and `ready_sound` and `zero_stabilized` show that such rows stabilize the
actual normalized zero `state` at every width (`normalized`, `nonzero`), with no nonzero-state
assumption.
-/

namespace FormalRV.Compile.EncoderZeroState

open Matrix FormalRV.Framework.PauliSem FormalRV.PauliRotation
open SignedPauliMatrix EncoderWirePlacement SignedEncoderTableau

def state (n : Nat) : Fin (2 ^ n) → ℂ := Pi.single 0 1

theorem zero_column (n : Nat) (f : Nat → FormalRV.BQCode.Pauli)
    (h : ∀ i < n, f i = .I ∨ f i = .Z) (row : Fin (2 ^ n)) :
    opsMat n f row 0 = if row = 0 then 1 else 0 := by
  induction n generalizing f with
  | zero => fin_cases row; simp [opsMat_zero]
  | succ n ih =>
      letI : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective row
      change opsMat (n + 1) f (finProdFinEquiv (a, b)) (finProdFinEquiv (0, 0)) = _
      rw [opsMat_succ_apply, ih (fun i ↦ f (i + 1)) (fun i hi ↦ h (i + 1) (by omega))]
      have low : (f 0).toMatrix b 0 = if b = 0 then 1 else 0 := by
        rcases h 0 (by omega) with hh | hh <;>
          rw [hh] <;> fin_cases b <;> simp [FormalRV.BQCode.Pauli.toMatrix]
      rw [low]
      change ((if a = 0 then (1 : ℂ) else 0) * if b = 0 then 1 else 0) =
        if finProdFinEquiv (a, b) = finProdFinEquiv ((0 : Fin (2 ^ n)), (0 : Fin 2))
          then 1 else 0
      simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

theorem zero_stabilized (n : Nat) (f : Nat → FormalRV.BQCode.Pauli)
    (h : ∀ i < n, f i = .I ∨ f i = .Z) : opsMat n f *ᵥ state n = state n := by
  ext i
  simp [state, Matrix.mulVec_single, zero_column n f h, Pi.single_apply, eq_comm]

def ready {n : Nat} (r : Row n) : Bool :=
  r.1 == .plus && (List.finRange (n + 2)).all (fun i ↦ r.2 i == .I || r.2 i == .Z)

theorem phase_beq (a b : Phase) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide +kernel

theorem pauli_beq (a b : Pauli) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide +kernel

theorem ready_sound {n : Nat} (r : Row n) (h : ready r = true) :
    observable r *ᵥ state (n + 2) = state (n + 2) := by
  simp only [ready, Bool.and_eq_true, phase_beq] at h
  rw [observable, h.1]
  simp only [phaseScalar, one_smul]
  apply zero_stabilized
  intro i hi
  have hr := List.all_eq_true.mp h.2 ⟨i, hi⟩ (List.mem_finRange _)
  simp only [Bool.or_eq_true, pauli_beq] at hr
  rcases hr with hr | hr <;> simp [extend, hi, hr, pauliBQ]

theorem normalized (n : Nat) : star (state n) ⬝ᵥ state n = 1 := by
  simp [state, dotProduct, Pi.single_apply]

theorem nonzero (n : Nat) : state n ≠ 0 := by
  intro h
  have hn := normalized n
  simp [h] at hn

#verify_clean zero_column
#verify_clean zero_stabilized
#verify_clean phase_beq
#verify_clean pauli_beq
#verify_clean ready_sound
#verify_clean normalized
#verify_clean nonzero

end FormalRV.Compile.EncoderZeroState
