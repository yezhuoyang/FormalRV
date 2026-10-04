import FormalRV.Examples.EncoderPhase.Automatic
import FormalRV.Compile.System.Physical.SystemChannelPermutation

/-! The actual carrier-first physical registry becomes the check-low-bit canonical tensor
registry. This is a nonidentity coordinate change, not a physical routing instruction. -/
namespace FormalRV.Examples.EncoderPhase.RoleTransport

open Matrix FormalRV.Compile FormalRV.Framework FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecSys SystemTensorPermutation

def layout : PreparationRolePermutation.Layout Automatic.block 3 where
  physical i := (.anc, i.val)
  canonical := ![(.anc, 2), (.data, 0), (.data, 1)]
  physical_injective := by intro i j h; exact Fin.ext (congrArg Prod.snd h)
  canonical_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  matching := by
    intro i
    fin_cases i
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨2, by decide +kernel⟩
    · exact ⟨0, by decide +kernel⟩

noncomputable def σ := PreparationRolePermutation.permutation layout

theorem physical_registry : (List.finRange 3).map layout.physical =
    Baseline.ops.flatMap (Lifetimes.allocationKeys Automatic.env) := by decide +kernel

theorem moves : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 :=
  ⟨PreparationRolePermutation.permutation_at layout 0 1 (by decide +kernel),
    PreparationRolePermutation.permutation_at layout 1 2 (by decide +kernel),
    PreparationRolePermutation.permutation_at layout 2 0 (by decide +kernel)⟩

def rotate : Equiv.Perm (Fin 3) where
  toFun i := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  left_inv := by intro i; fin_cases i <;> decide +kernel
  right_inv := by intro i; fin_cases i <;> decide +kernel

theorem permutation_eq : σ = rotate := by
  apply Equiv.ext
  intro i
  fin_cases i
  · exact moves.1
  · exact moves.2.1
  · exact moves.2.2

theorem bit_order : basisPerm σ (3 : Fin 8) = 6 ∧ basisPerm σ (4 : Fin 8) = 1 := by
  rw [permutation_eq]
  decide +kernel

def tokens := (SystemEncoder.tokenize Automatic.env
  (SystemEncoder.Block.mk .anc 0 : SystemEncoder.Block 1)
  (PreparationRegion.select .encoder Automatic.discovered.2.events)).get (by decide +kernel)

def word := tokens.flatMap SystemEncoder.Token.instructions

theorem actual_encoder (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    SystemChannelPermutation.coordinates σ
        (krausApply [SystemControlled.chronologicalProduct
          (word.map EncoderExecution.operator)] ρ) =
      krausApply [SystemControlled.chronologicalProduct
        ((word.map (SystemChannelPermutation.move σ)).map EncoderExecution.operator)]
        (SystemChannelPermutation.coordinates σ ρ) := by
  rw [SystemChannelPermutation.kraus, List.map_singleton, SystemChannelPermutation.encoder_word]

theorem check_channel (ks : List (Matrix (Fin 2) (Fin 2) ℂ))
    (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    SystemChannelPermutation.coordinates σ (krausApply (ks.map (pad_u 3 0)) ρ) =
      krausApply (ks.map (pad_u 3 2)) (SystemChannelPermutation.coordinates σ ρ) := by
  simpa only [moves.2.2] using SystemChannelPermutation.single_channel σ (2 : Fin 3) ks ρ

theorem partition_bits (data : Fin 4) (check : Fin 2) :
    basisPerm σ (SystemTensorEmbedding.paddingIndex 2 1 (data, check)) =
      finProdFinEquiv (data, check) := by
  rw [permutation_eq]
  fin_cases data <;> fin_cases check <;> decide +kernel

theorem partition_matrix (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    (SystemChannelPermutation.coordinates σ ρ).submatrix
        (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) finProdFinEquiv =
      ρ.submatrix (SystemTensorEmbedding.paddingIndex 2 1)
        (SystemTensorEmbedding.paddingIndex 2 1) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change ρ ((basisPerm σ).symm (finProdFinEquiv (i, a)))
      ((basisPerm σ).symm (finProdFinEquiv (j, b))) = _
  rw [← partition_bits i a, ← partition_bits j b]
  simp

/-- Discard the actual check qubit, retaining the carrier density and all its correlations. -/
theorem release_check (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    PreparationExecution.partialTrace
        ((SystemChannelPermutation.coordinates σ ρ).submatrix
          (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) finProdFinEquiv) =
      PreparationExecution.partialTrace
        (ρ.submatrix (SystemTensorEmbedding.paddingIndex 2 1)
          (SystemTensorEmbedding.paddingIndex 2 1)) := by
  rw [partition_matrix]

/-- Releasing the two carrier wires retains the check state, rather than acting as identity. -/
theorem release_carrier (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    PreparationExecution.partialTrace
        (((SystemChannelPermutation.coordinates σ ρ).submatrix
          (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) finProdFinEquiv).submatrix
            (Prod.swap : Fin 2 × Fin 4 → Fin 4 × Fin 2) Prod.swap) =
      PreparationExecution.partialTrace
        ((ρ.submatrix (SystemTensorEmbedding.paddingIndex 2 1)
          (SystemTensorEmbedding.paddingIndex 2 1)).submatrix
            (Prod.swap : Fin 2 × Fin 4 → Fin 4 × Fin 2) Prod.swap) := by
  rw [partition_matrix]

#verify_clean physical_registry
#verify_clean moves
#verify_clean permutation_eq
#verify_clean bit_order
#verify_clean actual_encoder
#verify_clean check_channel
#verify_clean partition_bits
#verify_clean partition_matrix
#verify_clean release_check
#verify_clean release_carrier

end FormalRV.Examples.EncoderPhase.RoleTransport
