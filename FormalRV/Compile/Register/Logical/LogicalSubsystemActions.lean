import FormalRV.Compile.Register.Logical.LogicalSubsystem
import FormalRV.Compile.CodeBlock.CanonicalLogicalAction

/-!
# Logical axis actions transported through a logical subsystem split

This module shows that a generated active/hidden split transports each selected physical logical axis
to its exact active source axis (`split_axis`). The resulting action on the encoded block
(`block_action`) and the Kraus observation equations (`observation_action`) are derived uniformly from
it.
-/

namespace FormalRV.Compile.LogicalSubsystemActions

open LogicalSubsystem SystemTensorEmbedding SystemTensorPermutation
open FormalRV.PauliRotation FormalRV.PPM.Prog
open scoped Kronecker

variable {active hidden : Nat} {ports : Fin active → Fin (active + hidden)}

theorem split_axis (c : Certificate ports) (i : Fin active) (kind : PKind) :
    (axisMat (active + hidden) [⟨(ports i).val, kind⟩]).submatrix c.split c.split =
      (1 : Matrix (Fin (2 ^ hidden)) (Fin (2 ^ hidden)) ℂ) ⊗ₖ axisMat active [⟨i.val, kind⟩] := by
  have he := axisMat_reindex c.permutation (i.castAdd hidden) kind
  simp only [Fin.val_castAdd, c.placed i] at he
  rw [← axisMat_embed active hidden i.val kind i.isLt] at he
  rw [← he]
  ext ⟨h, l⟩ ⟨h', l'⟩
  change embed active hidden (axisMat active [⟨i.val, kind⟩])
      ((basisPerm c.permutation).symm
        (basisPerm c.permutation (paddingIndex active hidden (l, h))))
      ((basisPerm c.permutation).symm
        (basisPerm c.permutation (paddingIndex active hidden (l', h')))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, embed_apply]
  exact mul_comm _ _

variable {P : Type*} [Fintype P] [DecidableEq P]

theorem block_action (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden))))
    (A : Matrix P P ℂ) (i : Fin active) (kind : PKind)
    (h : A * full.matrix = full.matrix * axisMat (active + hidden) [⟨(ports i).val, kind⟩]) :
    A * (c.block full).matrix = (c.block full).matrix *
      ((1 : Matrix (Fin (2 ^ hidden)) (Fin (2 ^ hidden)) ℂ) ⊗ₖ axisMat active [⟨i.val, kind⟩]) := by
  have hr := BlockEncoding.reindex_intertwines _ _ _ h (Equiv.refl _) c.split
  rw [split_axis] at hr
  exact hr

theorem observation_action (c : Certificate ports)
    (full : BlockEncoding.Certificate P (Fin (2 ^ (active + hidden))))
    (A : Matrix P P ℂ) (i : Fin active) (kind : PKind)
    (h : A * full.matrix = full.matrix * axisMat (active + hidden) [⟨(ports i).val, kind⟩])
    (hA : A.conjTranspose = A) (branch : Fin (c.observation full).count) :
    (c.observation full).operator branch * A =
        axisMat active [⟨i.val, kind⟩] * (c.observation full).operator branch ∧
      A * ((c.observation full).operator branch).conjTranspose =
        ((c.observation full).operator branch).conjTranspose * axisMat active [⟨i.val, kind⟩] :=
  BlockObservation.operator_action (c.block full) _ _ hA
    (SignedPauliMatrix.opsMat_hermitian _ _) (block_action c full A i kind h) branch

#verify_clean split_axis
#verify_clean block_action
#verify_clean observation_action

end FormalRV.Compile.LogicalSubsystemActions
