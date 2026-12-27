import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackCoherentTail

/-!
# Add-back sign copy and conditional-adder family: pointwise facts

This module gives pointwise facts for the actual add-back sign copy and the conditional-adder family: the
input facts `InputFacts`, the copied word (`copied`, `copied_flag`, `copied_off`, `wrap_bit`,
`copied_shape`), its family index, and the word after the addition (`afterAdd`, `afterAdd_persistent`). The
clean-input facts are premises that an authored coherent source family must supply.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackLabels

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.BasisRail
open ModAddBackRow (flagW)
open HoareModAddBackChain (wrap)
open HoareModAddBackPlacement (Layout)
open HoareConstAddCoherent (Index indices labIn labOut)

structure InputFacts (off bits cb rOff b : Nat) (f : BasisFn) : Prop where
  flag : f (off + flagW bits) = false
  rail0 : ∀ k < bits + 1, f (off + 3 * k) = false
  rail1 : ∀ k < bits + 1, f (off + (3 * k + 1)) = b.testBit k
  rail2 : ∀ k < bits + 1, f (off + (3 * k + 2)) = false
  scratch : ∀ k < bits, f (cb + k) = false
  persistent : f (cb + rOff) = false

def copied (off bits : Nat) (f : BasisFn) : BasisFn :=
  FormalRV.Arithmetic.Gate.applyNat (.CX (off + (3 * bits + 1)) (off + flagW bits)) f

theorem copied_flag (off bits cb rOff b : Nat) (f : BasisFn)
    (hf : InputFacts off bits cb rOff b f) :
    copied off bits f (off + flagW bits) = b.testBit bits := by
  change update f _ (xor (f _) (f _)) _ = _
  rw [update_apply, ite_eq_left rfl, hf.flag, Bool.false_xor, hf.rail1 bits (by omega)]

theorem copied_off (off bits q : Nat) (f : BasisFn) (hq : q ≠ off + flagW bits) :
    copied off bits f q = f q := by
  change update f _ (xor (f _) (f _)) q = _
  rw [update_apply, ite_eq_right hq]

theorem wrap_bit (bits b : Nat) : (wrap bits b).testBit 0 = b.testBit bits := by
  unfold wrap
  cases b.testBit bits <;> decide

def index (dim off bits b : Nat) (f : BasisFn) : Index :=
  (bitWord (copied off bits f) dim, wrap bits b, b)

theorem index_mem (dim off bits b : Nat) (f : BasisFn) (hb : b < 2 ^ (bits + 1)) :
    index dim off bits b f ∈ indices true dim (bits + 1) := by
  rw [HoareConstAddCoherent.mem_indices]
  refine ⟨bitWord_lt _ _, ?_, hb⟩
  change wrap bits b < 2
  unfold wrap
  split <;> omega

theorem copied_shape (dim off bits cb rOff b : Nat) (f : BasisFn)
    (h : Layout dim off bits cb rOff) (hf : InputFacts off bits cb rOff b f) :
    ∀ q, q < dim → copied off bits f q =
      labIn true off (bits + 1) cb (flagW bits)
        (index dim off bits b f).1 (index dim off bits b f).2.1
        (index dim off bits b f).2.2 q := by
  refine HoareConstAddCoherent.labIn_of_facts true dim off (bits + 1) cb
    (flagW bits) (wrap bits b) b (copied off bits f) ?_ ?_ ?_ ?_ ?_
  · intro _
    rw [copied_flag off bits cb rOff b f hf, wrap_bit]
  · intro k hk
    rw [copied_off off bits _ f (by unfold flagW; omega)]
    exact hf.rail0 k hk
  · intro k hk
    rw [copied_off off bits _ f (by unfold flagW; omega)]
    exact hf.rail1 k hk
  · intro k hk
    rw [copied_off off bits _ f (by unfold flagW; omega)]
    exact hf.rail2 k hk
  · intro k hk
    have := h.records_after
    rw [copied_off off bits _ f (by unfold flagW; omega)]
    exact hf.scratch k (by omega)

def afterAdd (dim off bits cb p b : Nat) (f : BasisFn) : BasisFn :=
  labOut true off (bits + 1) cb (flagW bits) p
    (index dim off bits b f).1 (index dim off bits b f).2.1
    (index dim off bits b f).2.2

theorem afterAdd_persistent (dim off bits cb rOff p b : Nat) (f : BasisFn)
    (h : Layout dim off bits cb rOff) (hf : InputFacts off bits cb rOff b f) :
    afterAdd dim off bits cb p b f (cb + rOff) = false := by
  have hd := h.records_after
  have hp := h.persistent_after
  have hr := h.records_fit
  have hflag : cb + rOff ≠ off + flagW bits := by unfold flagW; omega
  unfold afterAdd labOut labIn
  rw [ite_eq_right (by omega), ite_eq_right (by simpa using! hflag), ite_eq_right (by omega)]
  change (bitWord (copied off bits f) dim).testBit (cb + rOff) = false
  rw [testBit_bitWord _ _ _ (by omega), copied_off off bits _ f hflag]
  exact hf.persistent

#verify_clean copied_flag
#verify_clean copied_off
#verify_clean wrap_bit
#verify_clean index_mem
#verify_clean copied_shape
#verify_clean afterAdd_persistent

end FormalRV.Audit.Gidney2025.HoareModAddBackLabels
