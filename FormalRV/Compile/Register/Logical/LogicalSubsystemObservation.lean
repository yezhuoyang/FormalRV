import FormalRV.Compile.Register.Logical.LogicalSubsystemComplement
import FormalRV.Compile.Register.Partial.PartialLogicalReduction

/-!
# Logical observation is independent of the spectator completion

This module proves that logical observation is independent of how the unused wires complete a
selected-port permutation. For two certificates it builds the hidden-coordinate change `difference` and
`hiddenChange` (with `difference_fixed`, `basis_trans` and `split`) and traces this bijective change
in `reduce` and `observation`, on arbitrary operators. `inactive_bit` covers the bits of wires outside
the selection.
-/

namespace FormalRV.Compile.LogicalSubsystemObservation

open LogicalSubsystem SystemTensorEmbedding SystemTensorPermutation
open scoped Matrix BigOperators

variable {active hidden : Nat} {ports : Fin active → Fin (active + hidden)}

def difference (c d : Certificate ports) := d.permutation.trans c.permutation.symm

theorem difference_fixed (c d : Certificate ports) (i : Fin active) :
    difference c d (i.castAdd hidden) = i.castAdd hidden := by
  change c.permutation.symm (d.permutation (i.castAdd hidden)) = _
  rw [d.placed, ← c.placed, Equiv.symm_apply_apply]

noncomputable def hiddenChange (c d : Certificate ports) :=
  LogicalSubsystemComplement.permutation (difference c d) (difference_fixed c d)

theorem basis_trans {n : Nat} (σ τ : Equiv.Perm (Fin n)) (state : Fin (2 ^ n)) :
    basisPerm (σ.trans τ) state = basisPerm τ (basisPerm σ state) := by
  obtain ⟨bits, rfl⟩ := finFunctionFinEquiv.surjective state
  simp [basisPerm_encode, Equiv.symm_trans_apply]

theorem split (c d : Certificate ports) (h : Fin (2 ^ hidden)) (l : Fin (2 ^ active)) :
    d.split (h, l) = c.split (basisPerm (hiddenChange c d) h, l) := by
  change basisPerm d.permutation (paddingIndex active hidden (l, h)) =
    basisPerm c.permutation (paddingIndex active hidden (l, basisPerm (hiddenChange c d) h))
  rw [hiddenChange,
    ← LogicalSubsystemComplement.basis (difference c d) (difference_fixed c d) h l]
  rw [← basis_trans]
  have he : (difference c d).trans c.permutation = d.permutation := by
    ext i
    simp [difference, Equiv.trans_apply]
  rw [he]

theorem reduce (c d : Certificate ports)
    (ρ : Matrix (Fin (2 ^ (active + hidden))) (Fin (2 ^ (active + hidden))) ℂ) :
    BlockObservation.reduce (ρ.submatrix c.split c.split) =
      BlockObservation.reduce (ρ.submatrix d.split d.split) := by
  ext i j
  change (∑ h, ρ (c.split (h, i)) (c.split (h, j))) =
    ∑ h, ρ (d.split (h, i)) (d.split (h, j))
  simp_rw [split c d]
  exact (Fintype.sum_equiv (basisPerm (hiddenChange c d)) _ _ (fun _ ↦ rfl)).symm

theorem observation {P : Type*} [Fintype P] [DecidableEq P]
    (c d : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden)))) (ρ : Matrix P P ℂ) :
    (c.observation full).run ρ = (d.observation full).run ρ := by
  unfold Certificate.observation
  rw [BlockObservation.run, BlockObservation.run]
  change BlockObservation.reduce
    ((full.matrix.submatrix (Equiv.refl _) c.split).conjTranspose * ρ *
      full.matrix.submatrix (Equiv.refl _) c.split) =
    BlockObservation.reduce
      ((full.matrix.submatrix (Equiv.refl _) d.split).conjTranspose * ρ *
        full.matrix.submatrix (Equiv.refl _) d.split)
  rw [PartialLogicalReduction.decode_reindex, PartialLogicalReduction.decode_reindex, reduce c d]

theorem inactive_bit (c : Certificate ports) (slot : Fin (active + hidden))
    (unselected : ∀ i, ports i ≠ slot) (h : Fin (2 ^ hidden)) (a b : Fin (2 ^ active)) :
    finFunctionFinEquiv.symm (c.split (h, a)) slot =
      finFunctionFinEquiv.symm (c.split (h, b)) slot := by
  let pre := c.permutation.symm slot
  have hlo : active ≤ pre.val := by
    by_contra hn
    have hl : pre.val < active := by omega
    let i : Fin active := ⟨pre.val, hl⟩
    have he : i.castAdd hidden = pre := by apply Fin.ext; rfl
    have hp := c.placed i
    rw [he] at hp
    exact unselected i (hp.symm.trans (c.permutation.apply_symm_apply slot))
  let j : Fin hidden := ⟨pre.val - active, by have hp := pre.isLt; omega⟩
  have hj : j.natAdd active = pre := by
    apply Fin.ext
    simp only [j, Fin.val_natAdd]
    omega
  have hs : slot = c.permutation (j.natAdd active) := by
    rw [hj]
    exact (c.permutation.apply_symm_apply slot).symm
  have he (l : Fin (2 ^ active)) :
      finFunctionFinEquiv.symm (c.split (h, l)) slot = finFunctionFinEquiv.symm h j := by
    rw [hs]
    change finFunctionFinEquiv.symm
      (basisPerm c.permutation (paddingIndex active hidden (l, h))) _ = _
    rw [basisPerm_bit, PartialLogicalShadow.padding_high]
  rw [he a, he b]

#verify_clean difference_fixed
#verify_clean basis_trans
#verify_clean split
#verify_clean reduce
#verify_clean observation
#verify_clean inactive_bit

end FormalRV.Compile.LogicalSubsystemObservation
