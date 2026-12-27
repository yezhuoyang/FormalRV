import FormalRV.Compile.Register.Block.BlockObservation
import FormalRV.Compile.System.Protocol.SystemTensorPermutation
import FormalRV.Compile.Register.Partial.PartialLogicalShadow

/-!
# Wire observation charts and partial trace

Partial trace depends on the selected source wires, not the chosen spectator coordinates. A `Certificate` is a
chart for selected `ports`; charts may use nested source and resource products, and only their exact bit laws
are required. `hidden` and `hiddenEquiv` relate the spectator coordinates of two charts (`source_index`,
`zero`, `index`, `hidden_inverse`), `reduce` shows that both give the same partial trace, and `extend` adds
wires.
-/

namespace FormalRV.Compile.WireObservationChart

open scoped BigOperators

variable {source width : Nat} {H K : Type*}

structure Certificate (ports : Fin source → Fin width) (H : Type*) where
  index : (H × Fin (2 ^ source)) ≃ Fin (2 ^ width)
  selected : ∀ h l i, finFunctionFinEquiv.symm (index (h, l)) (ports i) =
    finFunctionFinEquiv.symm l i
  inactive : ∀ wire, (∀ i, ports i ≠ wire) → ∀ h a b,
    finFunctionFinEquiv.symm (index (h, a)) wire =
      finFunctionFinEquiv.symm (index (h, b)) wire

variable {ports : Fin source → Fin width}

theorem source_index (a : Certificate ports H) (b : Certificate ports K)
    (h : H) (l : Fin (2 ^ source)) : (b.index.symm (a.index (h, l))).2 = l := by
  apply finFunctionFinEquiv.symm.injective
  funext i
  rw [← b.selected (b.index.symm (a.index (h, l))).1
    (b.index.symm (a.index (h, l))).2 i]
  rw [Prod.mk.eta, Equiv.apply_symm_apply, a.selected]

def hidden (a : Certificate ports H) (b : Certificate ports K) (h : H) : K :=
  (b.index.symm (a.index (h, 0))).1

theorem zero (a : Certificate ports H) (b : Certificate ports K) (h : H) :
    a.index (h, 0) = b.index (hidden a b h, 0) := by
  have he := b.index.apply_symm_apply (a.index (h, 0))
  change b.index ((b.index.symm (a.index (h, 0))).1,
    (b.index.symm (a.index (h, 0))).2) = a.index (h, 0) at he
  rw [source_index a b h 0] at he
  exact he.symm

theorem index (a : Certificate ports H) (b : Certificate ports K)
    (h : H) (l : Fin (2 ^ source)) : a.index (h, l) = b.index (hidden a b h, l) := by
  classical
  apply finFunctionFinEquiv.symm.injective
  funext wire
  by_cases hs : ∃ i, ports i = wire
  · obtain ⟨i, rfl⟩ := hs
    rw [a.selected, b.selected]
  · have hn : ∀ i, ports i ≠ wire := by simpa using! hs
    rw [a.inactive wire hn h l 0, b.inactive wire hn (hidden a b h) l 0, zero a b h]

theorem hidden_inverse (a : Certificate ports H) (b : Certificate ports K) (h : H) :
    hidden b a (hidden a b h) = h := by
  have he := (zero a b h).trans (zero b a (hidden a b h))
  exact (congrArg Prod.fst (a.index.injective he)).symm

def hiddenEquiv (a : Certificate ports H) (b : Certificate ports K) : H ≃ K where
  toFun := hidden a b
  invFun := hidden b a
  left_inv := hidden_inverse a b
  right_inv := hidden_inverse b a

theorem reduce [Fintype H] [Fintype K]
    (a : Certificate ports H) (b : Certificate ports K)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    BlockObservation.reduce (ρ.submatrix a.index a.index) =
      BlockObservation.reduce (ρ.submatrix b.index b.index) := by
  ext i j
  change (∑ h, ρ (a.index (h, i)) (a.index (h, j))) =
    ∑ k, ρ (b.index (k, i)) (b.index (k, j))
  simp_rw [index a b]
  exact Fintype.sum_equiv (hiddenEquiv a b) _ _ (fun _ ↦ rfl)

def extend (a : Certificate ports H) (extra : Nat) :
    Certificate (fun i ↦ (ports i).castAdd extra) (H × Fin (2 ^ extra)) where
  index :=
    ({ toFun := fun x ↦ (a.index (x.1.1, x.2), x.1.2)
       invFun := fun x ↦ (((a.index.symm x.1).1, x.2), (a.index.symm x.1).2)
       left_inv := by intro x; simp
       right_inv := by intro x; simp } :
      ((H × Fin (2 ^ extra)) × Fin (2 ^ source)) ≃ (Fin (2 ^ width) × Fin (2 ^ extra))).trans
        (SystemTensorEmbedding.paddingIndex width extra)
  selected := by
    intro h l i
    change finFunctionFinEquiv.symm
      (SystemTensorEmbedding.paddingIndex width extra (a.index (h.1, l), h.2))
        ((ports i).castAdd extra) = _
    rw [PartialLogicalShadow.padding_low, a.selected]
  inactive := by
    intro wire
    refine Fin.addCases ?_ ?_ wire
    · intro i outside h l m
      change finFunctionFinEquiv.symm
        (SystemTensorEmbedding.paddingIndex width extra (a.index (h.1, l), h.2))
          (i.castAdd extra) =
        finFunctionFinEquiv.symm
          (SystemTensorEmbedding.paddingIndex width extra (a.index (h.1, m), h.2))
            (i.castAdd extra)
      rw [PartialLogicalShadow.padding_low, PartialLogicalShadow.padding_low]
      apply a.inactive
      intro j hj
      exact outside j (congrArg (Fin.castAdd extra) hj)
    · intro i outside h l m
      change finFunctionFinEquiv.symm
        (SystemTensorEmbedding.paddingIndex width extra (a.index (h.1, l), h.2))
          (i.natAdd width) =
        finFunctionFinEquiv.symm
          (SystemTensorEmbedding.paddingIndex width extra (a.index (h.1, m), h.2))
            (i.natAdd width)
      rw [PartialLogicalShadow.padding_high, PartialLogicalShadow.padding_high]

#verify_clean extend
#verify_clean source_index
#verify_clean zero
#verify_clean index
#verify_clean hidden_inverse
#verify_clean hiddenEquiv
#verify_clean reduce

end FormalRV.Compile.WireObservationChart
