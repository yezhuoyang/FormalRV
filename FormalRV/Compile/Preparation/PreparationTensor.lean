import FormalRV.Compile.Preparation.PreparationStates

/-!
# Spectator separation and tensor encoders for preparation

This module proves spectator separation and builds tensor encoders for ideal preparation. Arbitrary spectator
operators commute with reset, under any explicit bijective virtual layout (`spectator_respects`,
`carrier_spectator_respects`). `pair` tensors two rectangular encoders and `triple` encodes three blocks, with
their isometry and fixed-state laws. The CCZ carrier `cczCarrier` uses three separate encoded blocks; its
three logical inputs remain entangled, and the proof never replaces the CCZ state by three independent
one-qubit resource states (`ccz_first_respects`, `ccz_second_respects`, `ccz_third_respects`).
-/

namespace FormalRV.Compile.PreparationTensor

open FormalRV.QParamPPM
open FormalRV.Compile.PreparationExecution
open FormalRV.Compile.PreparationStates
open Matrix Complex
open scoped BigOperators Kronecker

variable {s p : Type*} [Fintype s] [Fintype p] [DecidableEq s] [DecidableEq p]

noncomputable def overwrite (ψ : p → ℂ) (old : p) : Matrix p p ℂ :=
  fun i j ↦ if j = old then ψ i else 0

omit [Fintype s] [Fintype p] in
theorem resetKraus_tensor (ψ : p → ℂ) (old : p) :
    (resetKraus ψ old : Matrix (s × p) (s × p) ℂ) = 1 ⊗ₖ overwrite ψ old := by
  ext i j
  by_cases hs : i.1 = j.1 <;>
    simp [resetKraus, overwrite, Matrix.kroneckerMap_apply, Matrix.one_apply, hs]

/-- Arbitrary spectator operators commute with reset, including the adjoint Kraus operator. -/
theorem spectator_respects (S : Matrix s s ℂ) (ψ : p → ℂ) (old : p) :
    Respects (S ⊗ₖ (1 : Matrix p p ℂ)) (resetKraus ψ old) := by
  right
  constructor
  · rw [resetKraus_tensor, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  · rw [resetKraus_tensor, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- The same spectator law holds under any explicit bijective virtual layout. -/
theorem carrier_spectator_respects (carrier : Carrier d species)
    (S : Matrix (Fin carrier.spectators) (Fin carrier.spectators) ℂ)
    (old : Fin carrier.physical) :
    Respects ((S ⊗ₖ (1 : Matrix (Fin carrier.physical) (Fin carrier.physical) ℂ)).submatrix
      carrier.partition carrier.partition) (carrier.kraus old) := by
  obtain ⟨hleft, hright⟩ | ⟨hleft, hright⟩ := spectator_respects S carrier.prepared old
  · left
    constructor
    · simpa only [Carrier.kraus, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv] using!
        congrArg (fun M ↦ M.submatrix carrier.partition carrier.partition) hleft
    · simpa only [Carrier.kraus, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv] using!
        congrArg (fun M ↦ M.submatrix carrier.partition carrier.partition) hright
  · right
    constructor
    · simpa only [Carrier.kraus, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv] using!
        congrArg (fun M ↦ M.submatrix carrier.partition carrier.partition) hleft
    · simpa only [Carrier.kraus, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv] using!
        congrArg (fun M ↦ M.submatrix carrier.partition carrier.partition) hright

/-- Tensor two rectangular encoders with the repository's finite-product basis ordering. -/
noncomputable def pair {m n a b : Nat} (E : Matrix (Fin m) (Fin a) ℂ)
    (F : Matrix (Fin n) (Fin b) ℂ) : Matrix (Fin (m * n)) (Fin (a * b)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (E ⊗ₖ F)

theorem pair_one (m n : Nat) :
    pair (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp [pair, Matrix.reindex_apply]

theorem pair_mul {m n a b c e : Nat}
    (A : Matrix (Fin m) (Fin a) ℂ) (B : Matrix (Fin n) (Fin b) ℂ)
    (C : Matrix (Fin a) (Fin c) ℂ) (D : Matrix (Fin b) (Fin e) ℂ) :
    pair A B * pair C D = pair (A * C) (B * D) := by
  simp only [pair, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.mul_kronecker_mul]

theorem pair_adjoint {m n a b : Nat} (E : Matrix (Fin m) (Fin a) ℂ)
    (F : Matrix (Fin n) (Fin b) ℂ) :
    (pair E F).conjTranspose = pair E.conjTranspose F.conjTranspose := by
  simp only [pair, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker]

theorem pair_isometry {m n a b : Nat} (E : Matrix (Fin m) (Fin a) ℂ)
    (F : Matrix (Fin n) (Fin b) ℂ)
    (hE : E.conjTranspose * E = 1) (hF : F.conjTranspose * F = 1) :
    (pair E F).conjTranspose * pair E F = 1 := by
  rw [pair_adjoint, pair_mul, hE, hF, pair_one]

theorem pair_fixed_left {m n a b : Nat} (E : Matrix (Fin m) (Fin a) ℂ)
    (F : Matrix (Fin n) (Fin b) ℂ) (S : Matrix (Fin m) (Fin m) ℂ) (h : S * E = E) :
    pair S (1 : Matrix (Fin n) (Fin n) ℂ) * pair E F = pair E F := by
  rw [pair_mul, h, Matrix.one_mul]

theorem pair_fixed_right {m n a b : Nat} (E : Matrix (Fin m) (Fin a) ℂ)
    (F : Matrix (Fin n) (Fin b) ℂ) (S : Matrix (Fin n) (Fin n) ℂ) (h : S * F = F) :
    pair (1 : Matrix (Fin m) (Fin m) ℂ) S * pair E F = pair E F := by
  rw [pair_mul, h, Matrix.one_mul]

/-- Three distinct physical code blocks encode the full three-qubit CCZ resource. -/
noncomputable def triple {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ) :
    Matrix (Fin (n * (n * n))) (Fin 8) ℂ := pair E (pair E E)

theorem triple_isometry {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ)
    (hE : E.conjTranspose * E = 1) :
    (triple E).conjTranspose * triple E = 1 :=
  pair_isometry E (pair E E) hE (pair_isometry E E hE hE)

theorem triple_fixed_first {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (h : S * E = E) :
    pair S (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℂ) * triple E = triple E :=
  pair_fixed_left E (pair E E) S h

theorem triple_fixed_second {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (h : S * E = E) :
    pair (1 : Matrix (Fin n) (Fin n) ℂ) (pair S (1 : Matrix (Fin n) (Fin n) ℂ)) *
      triple E = triple E :=
  pair_fixed_right E (pair E E) _ (pair_fixed_left E E S h)

theorem triple_fixed_third {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (h : S * E = E) :
    pair (1 : Matrix (Fin n) (Fin n) ℂ) (pair (1 : Matrix (Fin n) (Fin n) ℂ) S) *
      triple E = triple E :=
  pair_fixed_right E (pair E E) _ (pair_fixed_right E E S h)

noncomputable def cczCarrier {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ) (spectators : Nat) :
    Carrier (Fin spectators × Fin (n * (n * n))) .cczState :=
  ⟨spectators, n * (n * n), Equiv.refl _, triple E⟩

theorem cczCarrier_normalized {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ)
    (hE : E.conjTranspose * E = 1) (spectators : Nat) :
    ∑ i, (cczCarrier E spectators).prepared i * star ((cczCarrier E spectators).prepared i) = 1 :=
  encoded_normalized _ (triple_isometry E hE) _ (ket_normalized .cczState)

theorem fixed_encoder_respects {a b : Nat} (E : Matrix (Fin a) (Fin b) ℂ)
    (S : Matrix (Fin a) (Fin a) ℂ) (hS : S.conjTranspose = S) (hE : S * E = E)
    (ψ : Fin b → ℂ) (spectators : Nat) (old : Fin a) :
    Respects ((1 : Matrix (Fin spectators) (Fin spectators) ℂ) ⊗ₖ S)
      (resetKraus (E.mulVec ψ) old) := by
  have hfixed : S.mulVec (E.mulVec ψ) = E.mulVec ψ := by rw [Matrix.mulVec_mulVec, hE]
  have hleft := resetKraus_fixed (s := Fin spectators) S _ hfixed old
  have hright := congrArg Matrix.conjTranspose hleft
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hS] at hright
  exact Or.inl ⟨hleft, hright⟩

theorem ccz_first_respects {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.conjTranspose = S) (hE : S * E = E)
    (spectators : Nat) (old : Fin (n * (n * n))) :
    Respects ((1 : Matrix (Fin spectators) (Fin spectators) ℂ) ⊗ₖ
      pair S (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℂ))
      ((cczCarrier E spectators).kraus old) := by
  apply fixed_encoder_respects (triple E) _ _ (triple_fixed_first E S hE) (ket .cczState)
  simp only [pair_adjoint, hS, Matrix.conjTranspose_one]

theorem ccz_second_respects {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.conjTranspose = S) (hE : S * E = E)
    (spectators : Nat) (old : Fin (n * (n * n))) :
    Respects ((1 : Matrix (Fin spectators) (Fin spectators) ℂ) ⊗ₖ
      pair (1 : Matrix (Fin n) (Fin n) ℂ) (pair S (1 : Matrix (Fin n) (Fin n) ℂ)))
      ((cczCarrier E spectators).kraus old) := by
  apply fixed_encoder_respects (triple E) _ _ (triple_fixed_second E S hE) (ket .cczState)
  simp only [pair_adjoint, hS, Matrix.conjTranspose_one]

theorem ccz_third_respects {n : Nat} (E : Matrix (Fin n) (Fin 2) ℂ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.conjTranspose = S) (hE : S * E = E)
    (spectators : Nat) (old : Fin (n * (n * n))) :
    Respects ((1 : Matrix (Fin spectators) (Fin spectators) ℂ) ⊗ₖ
      pair (1 : Matrix (Fin n) (Fin n) ℂ) (pair (1 : Matrix (Fin n) (Fin n) ℂ) S))
      ((cczCarrier E spectators).kraus old) := by
  apply fixed_encoder_respects (triple E) _ _ (triple_fixed_third E S hE) (ket .cczState)
  simp only [pair_adjoint, hS, Matrix.conjTranspose_one]

#verify_clean resetKraus_tensor
#verify_clean spectator_respects
#verify_clean carrier_spectator_respects
#verify_clean pair_isometry
#verify_clean triple_isometry
#verify_clean triple_fixed_first
#verify_clean triple_fixed_second
#verify_clean triple_fixed_third
#verify_clean cczCarrier_normalized
#verify_clean fixed_encoder_respects
#verify_clean ccz_first_respects
#verify_clean ccz_second_respects
#verify_clean ccz_third_respects

end FormalRV.Compile.PreparationTensor
