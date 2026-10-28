import FormalRV.Compile.Register.Partial.PartialLogicalLayout

/-!
# Rebinding a source interval in a partial logical layout

This module shows that replacing a contiguous source interval by fresh injective storage coordinates
preserves the partial layout. It defines the updated map `mapping` (`inside` and `outside` the
interval) and the resulting layout `certificate`; source holes outside the interval remain absent.
-/

namespace FormalRV.Compile.PartialLogicalRebind

variable {sourceWidth storageWidth count : Nat}
  (ports : Fin sourceWidth → Option (Fin storageWidth))
  (fresh : Fin count → Fin storageWidth) (start : Nat)

def mapping (i : Fin sourceWidth) : Option (Fin storageWidth) :=
  if h : start ≤ i.val ∧ i.val < start + count then
    some (fresh ⟨i.val - start, by omega⟩)
  else ports i

theorem outside (i : Fin sourceWidth) (h : ¬(start ≤ i.val ∧ i.val < start + count)) :
    mapping ports fresh start i = ports i := by simp [mapping, h]

theorem inside (i : Fin sourceWidth) (h : start ≤ i.val ∧ i.val < start + count) :
    mapping ports fresh start i = some (fresh ⟨i.val - start, by omega⟩) := by
  simp [mapping, h]

def certificate (old : PartialLogicalLayout.Certificate ports)
    (hf : Function.Injective fresh) (disjoint : ∀ i j, ports i ≠ some (fresh j)) :
    PartialLogicalLayout.Certificate (mapping ports fresh start) where
  injective := by
    intro i j value hi hj
    unfold mapping at hi hj
    split at hi <;> split at hj
    · have he := hf ((Option.some.inj hi).trans (Option.some.inj hj).symm)
      apply Fin.ext
      have hv := congrArg Fin.val he
      dsimp only at hv
      omega
    · exact False.elim (disjoint j _ (hj.trans hi.symm))
    · exact False.elim (disjoint i _ (hi.trans hj.symm))
    · exact old.injective i j value hi hj

#verify_clean outside
#verify_clean inside
#verify_clean certificate

end FormalRV.Compile.PartialLogicalRebind
