import FormalRV.Compile.System.Physical.PreparationRolePermutation
import FormalRV.Compile.System.Physical.EncoderChannels
import FormalRV.Compile.System.Physical.SystemReleaseChannels

/-! Coordinate changes commute with existing Kraus execution and partial trace. No channel is
replaced by an identity, and input densities need not be normalized, positive or separable. -/
namespace FormalRV.Compile.SystemChannelPermutation

open Matrix FormalRV.Framework FormalRV.QParamSpec.Hoare
open SystemTensorPermutation SignedEncoderTableau
open scoped BigOperators

noncomputable def coordinates {width : Nat} (σ : Equiv.Perm (Fin width)) :=
  Matrix.reindexAlgEquiv ℂ ℂ (basisPerm σ)

theorem conjugation {width : Nat} (σ : Equiv.Perm (Fin width))
    (K ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    coordinates σ (K * ρ * Kᴴ) =
      coordinates σ K * coordinates σ ρ * (coordinates σ K)ᴴ := by
  rw [map_mul, map_mul]
  rfl

theorem kraus {width : Nat} (σ : Equiv.Perm (Fin width))
    (ks : List (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ))
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    coordinates σ (krausApply ks ρ) =
      krausApply (ks.map (coordinates σ)) (coordinates σ ρ) := by
  induction ks with
  | nil => simp [krausApply_nil]
  | cons K ks ih => simp only [krausApply_cons, List.map_cons, map_add, conjugation, ih]

theorem single_channel {width : Nat} (σ : Equiv.Perm (Fin width)) (q : Fin width)
    (ks : List (Matrix (Fin 2) (Fin 2) ℂ))
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    coordinates σ (krausApply (ks.map (pad_u width (width - q.val - 1))) ρ) =
      krausApply (ks.map (pad_u width (width - (σ q).val - 1))) (coordinates σ ρ) := by
  rw [kraus]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro K _
  exact SystemSinglePermutation.reindex σ q K

def move {n : Nat} (σ : Equiv.Perm (Fin (n + 2))) (a : Instruction n) : Instruction n :=
  ⟨σ a.control, σ a.target, fun h ↦ a.distinct (σ.injective h), a.gate⟩

theorem encoder {n : Nat} (σ : Equiv.Perm (Fin (n + 2))) (a : Instruction n) :
    coordinates σ (EncoderExecution.operator a) = EncoderExecution.operator (move σ a) := by
  rcases a with ⟨c, t, h, g⟩
  cases g with
  | control g => exact SystemSinglePermutation.reindex σ c _
  | target g => exact SystemSinglePermutation.reindex σ t _
  | cnot =>
    have eq := SystemTensorEmbedding.controlledMatrix_reindex σ c t .x h
    rw [SystemPhasePrimitive.controlledMatrix_x_eq_applyMat _ _ _
      (fun he ↦ h (Fin.ext he)) c.isLt t.isLt,
      SystemPhasePrimitive.controlledMatrix_x_eq_applyMat _ _ _
        (fun he ↦ h (σ.injective (Fin.ext he))) (σ c).isLt (σ t).isLt] at eq
    exact eq

theorem encoder_word {n : Nat} (σ : Equiv.Perm (Fin (n + 2))) (gs : List (Instruction n)) :
    coordinates σ (SystemControlled.chronologicalProduct (gs.map EncoderExecution.operator)) =
      SystemControlled.chronologicalProduct ((gs.map (move σ)).map EncoderExecution.operator) := by
  induction gs with
  | nil => exact map_one _
  | cons g gs ih =>
    simp only [List.map_cons, EncoderConjugation.product_cons, map_mul, encoder, ih]

theorem sequence {width : Nat} (σ : Equiv.Perm (Fin width))
    (stages : List (List (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)))
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    coordinates σ (stages.foldl (fun state ks ↦ krausApply ks state) ρ) =
      (stages.map (List.map (coordinates σ))).foldl (fun state ks ↦ krausApply ks state)
        (coordinates σ ρ) := by
  induction stages generalizing ρ with
  | nil => rfl
  | cons ks stages ih => simp only [List.foldl_cons, List.map_cons, ih, kraus]

/-- Relabeling retained and discarded coordinates preserves the actual quantum partial trace. -/
theorem partial_trace {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {n : Nat} (kept : P ≃ Q) (discarded : Equiv.Perm (Fin n))
    (ρ : Matrix (P × Fin n) (P × Fin n) ℂ) :
    Matrix.reindex kept kept (PreparationExecution.partialTrace ρ) =
      PreparationExecution.partialTrace
        (Matrix.reindex (Equiv.prodCongr kept discarded) (Equiv.prodCongr kept discarded) ρ) := by
  ext i j
  change (∑ k, ρ (kept.symm i, k) (kept.symm j, k)) =
    ∑ k, ρ (kept.symm i, discarded.symm k) (kept.symm j, discarded.symm k)
  exact (Equiv.sum_comp discarded.symm _).symm

#verify_clean conjugation
#verify_clean kraus
#verify_clean single_channel
#verify_clean encoder
#verify_clean encoder_word
#verify_clean sequence
#verify_clean partial_trace

end FormalRV.Compile.SystemChannelPermutation
