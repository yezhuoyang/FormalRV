import FormalRV.Compile.Register.Disjoint.DisjointRebindingChart
import FormalRV.Compile.Register.ResourceRebinding
import FormalRV.Compile.Register.SpectatorReset

/-!
# Quantum reset after rebinding on disjoint source and resource coordinates

This module proves that the common source/resource coordinates implement quantum reset after a
source port is rebound. It defines the joint coordinate map `joint` and the observed states `before`
and `after`, relates them to the register by `before_reindex` and `after_reindex`, and proves the
reset law `reset` together with its packed forms `packed_reset` and `reset_packed` (through
`sourceRest`). Source coherence, entanglement with the old destination, and all discarded spectators
are included.
-/

namespace FormalRV.Compile.DisjointRebindingQuantum

open PreparationExecution EncodedBlockReset
open scoped Matrix BigOperators

variable {source resource count width : Nat} {S R : Type*}
  [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]
  (p : Fin source → Fin width) (q : Fin resource → Fin width)
  (destination : Fin count → Fin source) (used : Fin count → Fin resource)
  (src : WireObservationChart.Certificate destination S)
  (res : WireObservationChart.Certificate used R)
  (hp : Function.Injective p) (hq : Function.Injective q) (disjoint : ∀ i j, p i ≠ q j)

def joint :
    (((Fin (2 ^ (width - (source + resource))) × S) × Fin (2 ^ count)) ×
      (R × Fin (2 ^ count))) ≃ Fin (2 ^ width) :=
  ({ toFun := fun x ↦
       (x.1.1.1, (src.index (x.1.1.2, x.1.2), res.index x.2))
     invFun := fun x ↦
       (((x.1, (src.index.symm x.2.1).1), (src.index.symm x.2.1).2), res.index.symm x.2.2)
     left_inv := by intro x; simp
     right_inv := by intro x; simp } :
    (((Fin (2 ^ (width - (source + resource))) × S) × Fin (2 ^ count)) ×
      (R × Fin (2 ^ count))) ≃
        (Fin (2 ^ (width - (source + resource))) ×
          (Fin (2 ^ source) × Fin (2 ^ resource)))).trans
            (DisjointLogicalChart.index p q hp hq disjoint)

noncomputable def before (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :=
  BlockObservation.reduce (ρ.submatrix (DisjointLogicalChart.before p q hp hq disjoint).index
    (DisjointLogicalChart.before p q hp hq disjoint).index)

noncomputable def after (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :=
  BlockObservation.reduce
    (ρ.submatrix (DisjointRebindingChart.afterIndex p q destination used src res hp hq disjoint)
      (DisjointRebindingChart.afterIndex p q destination used src res hp hq disjoint))

omit [Fintype S] [DecidableEq S] [DecidableEq R] in
theorem before_reindex (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    (before p q hp hq disjoint ρ).submatrix src.index src.index =
      ResourceRebinding.discard (ResourceRebinding.before
        (ρ.submatrix (joint p q destination used src res hp hq disjoint)
          (joint p q destination used src res hp hq disjoint))) := by
  ext i j
  simp only [before, BlockObservation.reduce, Matrix.submatrix_apply,
    ResourceRebinding.discard, ResourceRebinding.before, partialTrace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  have he := Fintype.sum_equiv res.index
    (fun r ↦ ρ (DisjointLogicalChart.index p q hp hq disjoint (t, (src.index i, res.index r)))
      (DisjointLogicalChart.index p q hp hq disjoint (t, (src.index j, res.index r))))
    (fun r ↦ ρ (DisjointLogicalChart.index p q hp hq disjoint (t, (src.index i, r)))
      (DisjointLogicalChart.index p q hp hq disjoint (t, (src.index j, r)))) (fun _ ↦ rfl)
  simpa only [Fintype.sum_prod_type] using! he.symm

omit [Fintype S] [DecidableEq S] [DecidableEq R] in
theorem after_reindex (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    (after p q destination used src res hp hq disjoint ρ).submatrix src.index src.index =
      ResourceRebinding.discard (ResourceRebinding.after
        (ρ.submatrix (joint p q destination used src res hp hq disjoint)
          (joint p q destination used src res hp hq disjoint))) := by
  ext i j
  simp [after, BlockObservation.reduce, ResourceRebinding.discard, ResourceRebinding.after,
    DisjointRebindingChart.afterIndex, DisjointRebindingChart.rewire, joint, Fintype.sum_prod_type]

theorem reset (hidden : R) (ψ : Fin (2 ^ count) → ℂ)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    after p q destination used src res hp hq disjoint
        (resetAlong (joint p q destination used src res hp hq disjoint).symm
          (EncodedResourceReset.prepared hidden ψ) ρ) =
      resetAlong src.index.symm ψ (before p q hp hq disjoint ρ) := by
  have he :
      (after p q destination used src res hp hq disjoint
        (resetAlong (joint p q destination used src res hp hq disjoint).symm
          (EncodedResourceReset.prepared hidden ψ) ρ)).submatrix src.index src.index =
      (resetAlong src.index.symm ψ (before p q hp hq disjoint ρ)).submatrix
        src.index src.index := by
    rw [after_reindex]
    have ht : (resetAlong (joint p q destination used src res hp hq disjoint).symm
        (EncodedResourceReset.prepared hidden ψ) ρ).submatrix
          (joint p q destination used src res hp hq disjoint)
          (joint p q destination used src res hp hq disjoint) =
        deliver (EncodedResourceReset.prepared hidden ψ)
          (ρ.submatrix (joint p q destination used src res hp hq disjoint)
            (joint p q destination used src res hp hq disjoint)) := by simp [resetAlong]
    rw [ht, ResourceRebinding.observed_reset, ← before_reindex]
    simp [resetAlong]
  ext i j
  obtain ⟨i, rfl⟩ := src.index.surjective i
  obtain ⟨j, rfl⟩ := src.index.surjective j
  exact congrFun (congrFun he i) j

def sourceRest :
    ((Fin (2 ^ (width - (source + resource))) × S) × Fin (2 ^ count)) ≃
      (Fin (2 ^ (width - (source + resource))) × Fin (2 ^ source)) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) src.index)

theorem packed_reset (hidden : R) (ψ : Fin (2 ^ count) → ℂ)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    resetAlong (joint p q destination used src res hp hq disjoint).symm
        (EncodedResourceReset.prepared hidden ψ) ρ =
      resetAlong (DisjointLogicalChart.resource p q hp hq disjoint).index.symm
        (fun r ↦ EncodedResourceReset.prepared hidden ψ (res.index.symm r)) ρ := by
  have he : (joint p q destination used src res hp hq disjoint).symm =
      (DisjointLogicalChart.resource p q hp hq disjoint).index.symm.trans
        (Equiv.prodCongr (sourceRest destination src).symm res.index.symm) := by
    ext state <;> simp [joint, DisjointLogicalChart.resource, sourceRest]
  rw [he]
  exact SpectatorReset.reindex _ (sourceRest destination src) res.index
    (EncodedResourceReset.prepared hidden ψ) ρ

theorem reset_packed (hidden : R) (ψ : Fin (2 ^ count) → ℂ)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    after p q destination used src res hp hq disjoint
        (resetAlong (DisjointLogicalChart.resource p q hp hq disjoint).index.symm
          (fun r ↦ EncodedResourceReset.prepared hidden ψ (res.index.symm r)) ρ) =
      resetAlong src.index.symm ψ (before p q hp hq disjoint ρ) := by
  rw [← packed_reset p q destination used src res hp hq disjoint, reset]

#verify_clean packed_reset
#verify_clean reset_packed
#verify_clean before_reindex
#verify_clean after_reindex
#verify_clean reset

end FormalRV.Compile.DisjointRebindingQuantum
