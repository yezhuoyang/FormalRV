import FormalRV.Compile.Register.Disjoint.DisjointLogicalChart

/-!
# Wire chart for rebinding a source port to a resource

Rebinding a source port selects the new resource coordinate in the common register of
`DisjointLogicalChart`. This module defines the rebound selection `selection` (with `selection_at` for
rebound ports and `selection_outside` for untouched ones), the coordinate rearrangement `rewire` with
its bit laws `source_bit` and `untouched`, and the post-rebinding chart index `afterIndex` and
certificate `after`. The old destination values and the unused resource values become hidden
coordinates.
-/

namespace FormalRV.Compile.DisjointRebindingChart

variable {source resource count width : Nat} {S R : Type*}
  (p : Fin source → Fin width) (q : Fin resource → Fin width)
  (destination : Fin count → Fin source) (used : Fin count → Fin resource)

noncomputable def selection (i : Fin source) : Fin width := by
  classical
  exact if h : ∃ j, destination j = i then q (used h.choose) else p i

theorem selection_at (hd : Function.Injective destination) (j : Fin count) :
    selection p q destination used (destination j) = q (used j) := by
  classical
  have h : ∃ k, destination k = destination j := ⟨j, rfl⟩
  simp only [selection, dite_eq_left h]
  rw [hd h.choose_spec]

theorem selection_outside (i : Fin source) (h : ¬∃ j, destination j = i) :
    selection p q destination used i = p i := by simp [selection, h]

variable (src : WireObservationChart.Certificate destination S)
  (res : WireObservationChart.Certificate used R)

def rewire : ((Fin (2 ^ count) × R) × Fin (2 ^ source)) ≃
    (Fin (2 ^ source) × Fin (2 ^ resource)) where
  toFun x :=
    (src.index ((src.index.symm x.2).1, x.1.1),
      res.index (x.1.2, (src.index.symm x.2).2))
  invFun x :=
    (((src.index.symm x.1).2, (res.index.symm x.2).1),
      src.index ((src.index.symm x.1).1, (res.index.symm x.2).2))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem source_bit (a : Fin (2 ^ source)) (i : Fin count) :
    finFunctionFinEquiv.symm a (destination i) =
      finFunctionFinEquiv.symm (src.index.symm a).2 i := by
  have he := src.selected (src.index.symm a).1 (src.index.symm a).2 i
  simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using! he

theorem untouched (a : Fin (2 ^ source)) (old : Fin (2 ^ count)) (i : Fin source)
    (outside : ∀ j, destination j ≠ i) :
    finFunctionFinEquiv.symm (src.index ((src.index.symm a).1, old)) i =
      finFunctionFinEquiv.symm a i := by
  rw [src.inactive i outside (src.index.symm a).1 old (src.index.symm a).2]
  simp

variable (hp : Function.Injective p) (hq : Function.Injective q)
  (disjoint : ∀ i j, p i ≠ q j) (hd : Function.Injective destination)

def afterIndex :
    ((Fin (2 ^ (width - (source + resource))) × (Fin (2 ^ count) × R)) ×
      Fin (2 ^ source)) ≃ Fin (2 ^ width) :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (rewire destination used src res)).trans
      (DisjointLogicalChart.index p q hp hq disjoint))

noncomputable def after : WireObservationChart.Certificate (selection p q destination used)
    (Fin (2 ^ (width - (source + resource))) × (Fin (2 ^ count) × R)) where
  index := afterIndex p q destination used src res hp hq disjoint
  selected := by
    intro h a i
    change finFunctionFinEquiv.symm (DisjointLogicalChart.index p q hp hq disjoint
      (h.1, (src.index ((src.index.symm a).1, h.2.1),
        res.index (h.2.2, (src.index.symm a).2)))) (selection p q destination used i) = _
    by_cases hi : ∃ j, destination j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [selection_at p q destination used hd j, DisjointLogicalChart.right_bit, res.selected]
      exact (source_bit destination src a j).symm
    · rw [selection_outside p q destination used i hi, DisjointLogicalChart.left_bit]
      exact untouched destination src a h.2.1 i (by simpa using! hi)
  inactive := by
    classical
    intro wire outside h a b
    change finFunctionFinEquiv.symm (DisjointLogicalChart.index p q hp hq disjoint
      (h.1, (src.index ((src.index.symm a).1, h.2.1),
        res.index (h.2.2, (src.index.symm a).2)))) wire =
      finFunctionFinEquiv.symm (DisjointLogicalChart.index p q hp hq disjoint
        (h.1, (src.index ((src.index.symm b).1, h.2.1),
          res.index (h.2.2, (src.index.symm b).2)))) wire
    by_cases hpw : ∃ i, p i = wire
    · obtain ⟨i, rfl⟩ := hpw
      by_cases hi : ∃ j, destination j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [DisjointLogicalChart.left_bit, DisjointLogicalChart.left_bit,
          src.selected, src.selected]
      · exact False.elim (outside i (selection_outside p q destination used i hi))
    · by_cases hqw : ∃ i, q i = wire
      · obtain ⟨i, rfl⟩ := hqw
        by_cases hi : ∃ j, used j = i
        · obtain ⟨j, rfl⟩ := hi
          exact False.elim (outside (destination j) (selection_at p q destination used hd j))
        · rw [DisjointLogicalChart.right_bit, DisjointLogicalChart.right_bit]
          exact res.inactive i (by simpa using! hi) h.2.2 _ _
      · apply DisjointLogicalChart.inactive
        intro i hi
        obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
        cases j with
        | inl j => exact hpw ⟨j, by simpa [DisjointLogicalSelection.combine] using! hi⟩
        | inr j => exact hqw ⟨j, by simpa [DisjointLogicalSelection.combine] using! hi⟩

#verify_clean selection_at
#verify_clean selection_outside
#verify_clean rewire
#verify_clean source_bit
#verify_clean untouched
#verify_clean after

end FormalRV.Compile.DisjointRebindingChart
