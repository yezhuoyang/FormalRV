import FormalRV.Compile.Register.Disjoint.DisjointLogicalSelection
import FormalRV.Compile.Register.WireObservationChart
import FormalRV.Compile.Register.Logical.LogicalSubsystemObservation
import FormalRV.Compile.Register.Inventory.InventoryBlockChart

/-!
# Common basis chart for disjoint source and resource selections

This module gives two disjoint injective wire selections, a source selection `p` and a resource
selection `q`, one shared quantum basis chart `index` built from the common register decomposition of
`DisjointLogicalSelection`. The bit laws `bit`, `left_bit` and `right_bit` read selected wires off the
chart, and `inactive` shows that wires outside both selections do not depend on the selected values.
The wire-observation certificates `before` (source) and `resource` follow; the source observation
traces out both the resource values and the ambient spectators, so arbitrary source coherence is kept.
-/

namespace FormalRV.Compile.DisjointLogicalChart

open DisjointLogicalSelection SystemTensorEmbedding

variable {left right width : Nat} (p : Fin left → Fin width) (q : Fin right → Fin width)
  (hp : Function.Injective p) (hq : Function.Injective q) (disjoint : ∀ i j, p i ≠ q j)

def index :
    (Fin (2 ^ (width - (left + right))) × (Fin (2 ^ left) × Fin (2 ^ right))) ≃
      Fin (2 ^ width) :=
  ((Equiv.prodCongr (Equiv.refl _) (paddingIndex left right)).trans
    (generate p q hp hq disjoint).split).trans
      (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (capacity p q hp hq disjoint))))

theorem bit (h : Fin (2 ^ (width - (left + right))))
    (a : Fin (2 ^ left)) (b : Fin (2 ^ right)) (i : Fin (left + right)) :
    finFunctionFinEquiv.symm (index p q hp hq disjoint (h, (a, b))) (combine p q i) =
      finFunctionFinEquiv.symm (paddingIndex left right (a, b)) i := by
  change finFunctionFinEquiv.symm
    (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (capacity p q hp hq disjoint)))
      ((generate p q hp hq disjoint).split (h, paddingIndex left right (a, b))))
    (finCongr (Nat.add_sub_of_le (capacity p q hp hq disjoint))
      (positions p q hp hq disjoint i)) = _
  rw [InventoryBlockChart.cast_bit]
  exact (generate p q hp hq disjoint).bit h _ i

theorem left_bit (h : Fin (2 ^ (width - (left + right))))
    (a : Fin (2 ^ left)) (b : Fin (2 ^ right)) (i : Fin left) :
    finFunctionFinEquiv.symm (index p q hp hq disjoint (h, (a, b))) (p i) =
      finFunctionFinEquiv.symm a i := by
  have he := bit p q hp hq disjoint h a b (i.castAdd right)
  simpa [combine, PartialLogicalShadow.padding_low] using! he

theorem right_bit (h : Fin (2 ^ (width - (left + right))))
    (a : Fin (2 ^ left)) (b : Fin (2 ^ right)) (i : Fin right) :
    finFunctionFinEquiv.symm (index p q hp hq disjoint (h, (a, b))) (q i) =
      finFunctionFinEquiv.symm b i := by
  have he := bit p q hp hq disjoint h a b (i.natAdd left)
  simpa [combine, PartialLogicalShadow.padding_high] using! he

theorem inactive (wire : Fin width) (outside : ∀ i, combine p q i ≠ wire)
    (h : Fin (2 ^ (width - (left + right)))) (a c : Fin (2 ^ left))
    (b d : Fin (2 ^ right)) :
    finFunctionFinEquiv.symm (index p q hp hq disjoint (h, (a, b))) wire =
      finFunctionFinEquiv.symm (index p q hp hq disjoint (h, (c, d))) wire := by
  let dim := Nat.add_sub_of_le (capacity p q hp hq disjoint)
  have he : wire = finCongr dim ((finCongr dim).symm wire) := rfl
  rw [he]
  unfold index
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply]
  rw [InventoryBlockChart.cast_bit, InventoryBlockChart.cast_bit]
  apply LogicalSubsystemObservation.inactive_bit
  intro i hi
  exact outside i (congrArg (finCongr dim) hi)

def before : WireObservationChart.Certificate p
    (Fin (2 ^ (width - (left + right))) × Fin (2 ^ right)) where
  index :=
    ({ toFun := fun x ↦ (x.1.1, (x.2, x.1.2))
       invFun := fun x ↦ ((x.1, x.2.2), x.2.1)
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } :
      ((Fin (2 ^ (width - (left + right))) × Fin (2 ^ right)) × Fin (2 ^ left)) ≃
        (Fin (2 ^ (width - (left + right))) × (Fin (2 ^ left) × Fin (2 ^ right)))).trans
          (index p q hp hq disjoint)
  selected := fun h a i ↦ left_bit p q hp hq disjoint h.1 a h.2 i
  inactive := by
    classical
    intro wire outside h a b
    change finFunctionFinEquiv.symm (index p q hp hq disjoint (h.1, (a, h.2))) wire =
      finFunctionFinEquiv.symm (index p q hp hq disjoint (h.1, (b, h.2))) wire
    by_cases hr : ∃ j, q j = wire
    · obtain ⟨j, rfl⟩ := hr
      rw [right_bit, right_bit]
    · apply inactive
      intro i hi
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
      cases j with
      | inl j => exact outside j (by simpa [combine] using! hi)
      | inr j => exact hr ⟨j, by simpa [combine] using! hi⟩

def resource : WireObservationChart.Certificate q
    (Fin (2 ^ (width - (left + right))) × Fin (2 ^ left)) where
  index := (Equiv.prodAssoc _ _ _).trans (index p q hp hq disjoint)
  selected := fun h a i ↦ right_bit p q hp hq disjoint h.1 h.2 a i
  inactive := by
    classical
    intro wire outside h a b
    change finFunctionFinEquiv.symm (index p q hp hq disjoint (h.1, (h.2, a))) wire =
      finFunctionFinEquiv.symm (index p q hp hq disjoint (h.1, (h.2, b))) wire
    by_cases hl : ∃ i, p i = wire
    · obtain ⟨i, rfl⟩ := hl
      rw [left_bit, left_bit]
    · apply inactive
      intro i hi
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
      cases j with
      | inl j => exact hl ⟨j, by simpa [combine] using! hi⟩
      | inr j => exact outside j (by simpa [combine] using! hi)

#verify_clean resource
#verify_clean bit
#verify_clean left_bit
#verify_clean right_bit
#verify_clean inactive
#verify_clean before

end FormalRV.Compile.DisjointLogicalChart
