import FormalRV.Compile.System.Physical.PreparationRegion
import FormalRV.Compile.System.Physical.SystemSinglePermutation

/-! Turn an injective physical role assignment on complete equal-width registries into a
wire permutation. Registry matching is the local finite obligation; the quantum transport
does not depend on the spelling of registers or on the order chosen for the registries. -/
namespace FormalRV.Compile.PreparationRolePermutation

open FormalRV.QParamSpecSys

structure Layout {n : Nat} (block : SystemEncoder.Block n) (width : Nat) where
  physical : Fin width → Lifetimes.Key
  canonical : Fin width → Lifetimes.Key
  physical_injective : Function.Injective physical
  canonical_injective : Function.Injective canonical
  matching : ∀ i, ∃ j, PreparationRegion.roleKey block (physical i) = some (canonical j)

noncomputable def move {n width : Nat} {block : SystemEncoder.Block n}
    (layout : Layout block width) (i : Fin width) : Fin width :=
  Classical.choose (layout.matching i)

theorem move_matching {n width : Nat} {block : SystemEncoder.Block n}
    (layout : Layout block width) (i : Fin width) :
    PreparationRegion.roleKey block (layout.physical i) = some (layout.canonical (move layout i)) :=
  Classical.choose_spec (layout.matching i)

theorem move_injective {n width : Nat} {block : SystemEncoder.Block n}
    (layout : Layout block width) : Function.Injective (move layout) := by
  intro i j equal
  apply layout.physical_injective
  apply PreparationRegion.roleKey_injective block _ _ (layout.canonical (move layout i))
  · exact move_matching layout i
  · rw [equal]
    exact move_matching layout j

noncomputable def permutation {n width : Nat} {block : SystemEncoder.Block n}
    (layout : Layout block width) : Equiv.Perm (Fin width) :=
  Equiv.ofBijective (move layout)
    ⟨move_injective layout, Finite.surjective_of_injective (move_injective layout)⟩

theorem permutation_matching {n width : Nat} {block : SystemEncoder.Block n}
    (layout : Layout block width) (i : Fin width) :
    PreparationRegion.roleKey block (layout.physical i) =
      some (layout.canonical (permutation layout i)) := move_matching layout i

/-- Concrete coordinate lookup does not need to unfold the noncomputable equivalence. -/
theorem permutation_at {n width : Nat} {block : SystemEncoder.Block n}
    (layout : Layout block width) (i j : Fin width)
    (h : PreparationRegion.roleKey block (layout.physical i) = some (layout.canonical j)) :
    permutation layout i = j := by
  apply layout.canonical_injective
  exact Option.some.inj ((permutation_matching layout i).symm.trans h)

/-- Every padded local gate or Kraus term follows the physical-to-canonical registry matching. -/
theorem single {n width : Nat} {block : SystemEncoder.Block n}
    (layout : Layout block width) (i j : Fin width)
    (h : PreparationRegion.roleKey block (layout.physical i) = some (layout.canonical j))
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (SystemTensorPermutation.basisPerm (permutation layout))
        (SystemTensorPermutation.basisPerm (permutation layout))
        (FormalRV.Framework.pad_u width (width - i.val - 1) M) =
      FormalRV.Framework.pad_u width (width - j.val - 1) M := by
  rw [SystemSinglePermutation.reindex, permutation_at layout i j h]

theorem controlled {n width : Nat} {block : SystemEncoder.Block n}
    (layout : Layout block width) (c t d e : Fin width) (different : c ≠ t)
    (hc : PreparationRegion.roleKey block (layout.physical c) = some (layout.canonical d))
    (ht : PreparationRegion.roleKey block (layout.physical t) = some (layout.canonical e))
    (kind : FormalRV.PPM.Prog.PKind) :
    Matrix.reindex (SystemTensorPermutation.basisPerm (permutation layout))
        (SystemTensorPermutation.basisPerm (permutation layout))
        (SystemPhasePrimitive.controlledMatrix width c.val t.val kind) =
      SystemPhasePrimitive.controlledMatrix width d.val e.val kind := by
  rw [SystemTensorEmbedding.controlledMatrix_reindex _ c t kind different,
    permutation_at layout c d hc, permutation_at layout t e ht]

#verify_clean move_matching
#verify_clean move_injective
#verify_clean permutation_matching
#verify_clean permutation_at
#verify_clean single
#verify_clean controlled

end FormalRV.Compile.PreparationRolePermutation
