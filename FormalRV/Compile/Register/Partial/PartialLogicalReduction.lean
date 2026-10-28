import FormalRV.Compile.Register.Partial.PartialLogicalObservation
import FormalRV.Compile.Register.Encoded.EncodedBlockReset

/-!
# Signed physical decoding separated from the partial logical observation

This module separates signed physical decoding from the cursor's partial logical observation. It
defines the reindexing `index` and the remaining operation `run`, and proves `decode_reindex`,
`observation`, `encoded` and `entry`. The remaining operation depends only on selected logical wires and
zero-inserted source holes.
-/

namespace FormalRV.Compile.PartialLogicalReduction

open PartialLogicalLayout EncodingIsometry
open scoped Matrix

variable {sourceWidth storageWidth : Nat}
  {ports : Fin sourceWidth → Option (Fin storageWidth)}

def index (c : Certificate ports) :=
  c.physicalLayout.split.trans
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le c.physical_capacity)))

noncomputable def run (c : Certificate ports)
    (ρ : Matrix (Fin (2 ^ storageWidth)) (Fin (2 ^ storageWidth)) ℂ) :=
  encodeDensity (PartialLogicalObservation.inclusion ports)
    (BlockObservation.reduce (ρ.submatrix (index c) (index c)))

variable {P : Type*} [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
theorem decode_reindex {L L' : Type*} [Fintype L] [Fintype L']
    (E : Matrix P L ℂ) (logical : L' ≃ L) (ρ : Matrix P P ℂ) :
    (E.submatrix (Equiv.refl _) logical).conjTranspose * ρ *
        E.submatrix (Equiv.refl _) logical =
      (E.conjTranspose * ρ * E).submatrix logical logical := by
  change (E.conjTranspose.submatrix logical (Equiv.refl _)) *
    (ρ.submatrix (Equiv.refl _) (Equiv.refl _)) *
      E.submatrix (Equiv.refl _) logical = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem observation (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth))) (ρ : Matrix P P ℂ) :
    (PartialLogicalObservation.observation c full).run ρ =
      run c (full.matrix.conjTranspose * ρ * full.matrix) := by
  rw [PartialLogicalObservation.observation_run]
  unfold PartialLogicalObservation.physicalObservation LogicalSubsystem.Certificate.observation
  rw [BlockObservation.run]
  have hm : (c.physicalLayout.block (PartialLogicalObservation.physicalBlock c full)).matrix =
      full.matrix.submatrix (Equiv.refl _) (index c) := rfl
  rw [hm, decode_reindex]
  rfl

theorem encoded (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ storageWidth)))
    (ρ : Matrix (Fin (2 ^ storageWidth)) (Fin (2 ^ storageWidth)) ℂ) :
    (PartialLogicalObservation.observation c full).run (encodeDensity full.matrix ρ) =
      run c ρ := by
  rw [observation, EncodedBlockReset.decode_encode full.matrix full.isometry]

omit [Fintype P] [DecidableEq P] in
theorem entry (c : Certificate ports)
    (ρ : Matrix (Fin (2 ^ storageWidth)) (Fin (2 ^ storageWidth)) ℂ)
    (ha hb : Fin (2 ^ (sourceWidth - (support ports).length)))
    (a b : Fin (2 ^ (support ports).length)) :
    run c ρ (PartialLogicalObservation.sourceIndex ports (ha, a))
        (PartialLogicalObservation.sourceIndex ports (hb, b)) =
      if ha = 0 ∧ hb = 0 then
        BlockObservation.reduce (ρ.submatrix (index c) (index c)) a b else 0 := by
  by_cases hha : ha = 0 <;> by_cases hhb : hb = 0 <;>
    simp [run, encodeDensity, Matrix.mul_apply, Matrix.conjTranspose_apply,
    PartialLogicalObservation.inclusion_entry,
    (PartialLogicalObservation.sourceIndex ports).injective.eq_iff,
    Prod.mk.injEq, ite_and, ite_mul, mul_ite, apply_ite, hha, hhb]

#verify_clean decode_reindex
#verify_clean observation
#verify_clean encoded
#verify_clean entry

end FormalRV.Compile.PartialLogicalReduction
