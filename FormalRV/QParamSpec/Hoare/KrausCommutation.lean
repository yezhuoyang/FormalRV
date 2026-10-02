import FormalRV.QParamSpec.Hoare.KrausForm

/-!
Commutation for the existing Kraus-list semantics. Lists may describe a complete channel,
one retained measurement outcome, or a reset with its old basis value discarded. Nothing
assumes a product input, normalization, unitarity, or an initially clean ancilla.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.KrausCommutation

open FormalRV.Framework Matrix

theorem conjugations {dim : Nat} {A B : Square dim} (h : Commute A B)
    (ρ : DensityMat dim) :
    A * (B * ρ * Bᴴ) * Aᴴ = B * (A * ρ * Aᴴ) * Bᴴ := by
  have adj := congrArg Matrix.conjTranspose h.eq
  simp only [Matrix.conjTranspose_mul] at adj
  calc
    A * (B * ρ * Bᴴ) * Aᴴ = (A * B) * ρ * (Bᴴ * Aᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = (B * A) * ρ * (Aᴴ * Bᴴ) := by rw [h.eq, adj]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem apply_add {dim : Nat} (ks : List (Square dim)) (ρ σ : DensityMat dim) :
    krausApply ks (ρ + σ) = krausApply ks ρ + krausApply ks σ := by
  induction ks with
  | nil => simp [krausApply_nil]
  | cons K ks ih =>
    simp only [krausApply_cons, Matrix.mul_add, Matrix.add_mul, ih]
    abel

theorem apply_zero {dim : Nat} (ks : List (Square dim)) : krausApply ks 0 = 0 := by
  simp [krausApply]

theorem apply_conjugation {dim : Nat} (ks : List (Square dim)) (B : Square dim)
    (h : ∀ A ∈ ks, Commute A B) (ρ : DensityMat dim) :
    krausApply ks (B * ρ * Bᴴ) = B * krausApply ks ρ * Bᴴ := by
  induction ks with
  | nil => simp [krausApply_nil]
  | cons A ks ih =>
    rw [krausApply_cons, krausApply_cons, Matrix.mul_add, Matrix.add_mul]
    rw [conjugations (h A (by simp))]
    rw [ih (fun K hK ↦ h K (by simp [hK]))]

/-- Pairwise Kraus commutation implies channel commutation, also for subnormalized branches. -/
theorem apply_commute {dim : Nat} (as bs : List (Square dim))
    (h : ∀ A ∈ as, ∀ B ∈ bs, Commute A B) :
    Function.Commute (krausApply as) (krausApply bs) := by
  intro ρ
  induction bs with
  | nil => simp [krausApply_nil, apply_zero]
  | cons B bs ih =>
    rw [krausApply_cons, apply_add, krausApply_cons]
    rw [apply_conjugation as B (fun A hA ↦ h A hA B (by simp))]
    rw [ih (fun A hA K hK ↦ h A hA K (by simp [hK]))]

/-- A local channel can cross any Kraus family proved to avoid that wire. -/
theorem pads_commute {dim w : Nat} (ks : List (Square dim))
    (singleWire : List (Matrix (Fin 2) (Fin 2) ℂ))
    (separated : ∀ K ∈ ks, PadComm dim w K) :
    Function.Commute (krausApply ks) (krausApply (singleWire.map (pad_u dim w))) := by
  apply apply_commute
  intro A hA B hB
  obtain ⟨N, _, rfl⟩ := List.mem_map.mp hB
  exact separated A hA N

theorem distinct_pads {dim v w : Nat} (different : v ≠ w)
    (left right : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    Function.Commute (krausApply (left.map (pad_u dim v)))
      (krausApply (right.map (pad_u dim w))) := by
  apply pads_commute
  intro K hK
  obtain ⟨N, _, rfl⟩ := List.mem_map.mp hK
  exact PadComm.of_pad different N

#verify_clean conjugations
#verify_clean apply_add
#verify_clean apply_zero
#verify_clean apply_conjugation
#verify_clean apply_commute
#verify_clean pads_commute
#verify_clean distinct_pads

end FormalRV.QParamSpec.Hoare.KrausCommutation
