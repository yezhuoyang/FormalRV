import FormalRV.Compile.Register.Partial.PartialLogicalShadow

/-!
# Involution exchanging bound source shadows with storage wires

This module defines an explicit involution that exchanges each bound source shadow with its storage
wire: `reverse` inverts the partial map (`reverse_sound`, `reverse_complete`), `swap` is involutive
(`involutive`), and `exchange` and `permutation` are the resulting permutations. Its source selection
`selected` is the totalized partial cursor map (`placed`, `hidden_placed`, `layout`), with no swap on an
unbound source hole.
-/

namespace FormalRV.Compile.PartialLogicalSwap

open PartialLogicalLayout

variable {sourceWidth storageWidth : Nat}
  (ports : Fin sourceWidth → Option (Fin storageWidth))

def reverse (slot : Fin storageWidth) : Option (Fin sourceWidth) :=
  (List.finRange sourceWidth).find? (fun i ↦ ports i == some slot)

theorem reverse_sound (slot : Fin storageWidth) (i : Fin sourceWidth)
    (h : reverse ports slot = some i) : ports i = some slot := by
  simpa only [reverse, beq_iff_eq] using! List.find?_some h

theorem reverse_complete (c : Certificate ports) (i : Fin sourceWidth) (slot : Fin storageWidth)
    (h : ports i = some slot) : reverse ports slot = some i := by
  have hs : (reverse ports slot).isSome = true := by
    apply List.find?_isSome.mpr
    exact ⟨i, by simp, by simp [h]⟩
  cases hr : reverse ports slot with
  | none => simp [hr] at hs
  | some j =>
    have hj := reverse_sound ports slot j hr
    have he := c.injective j i slot hj h
    simp only [he]

def swap : Fin sourceWidth ⊕ Fin storageWidth → Fin sourceWidth ⊕ Fin storageWidth
  | .inl i => match ports i with
      | some slot => .inr slot
      | none => .inl i
  | .inr slot => match reverse ports slot with
      | some i => .inl i
      | none => .inr slot

theorem involutive (c : Certificate ports) : Function.Involutive (swap ports) := by
  intro value
  cases value with
  | inl i =>
    cases hi : ports i with
    | none => simp [swap, hi]
    | some slot => simp [swap, hi, reverse_complete ports c i slot hi]
  | inr slot =>
    cases hr : reverse ports slot with
    | none => simp [swap, hr]
    | some i => simp [swap, hr, reverse_sound ports slot i hr]

def exchange (c : Certificate ports) : Equiv.Perm (Fin sourceWidth ⊕ Fin storageWidth) where
  toFun := swap ports
  invFun := swap ports
  left_inv := involutive ports c
  right_inv := involutive ports c

/-- The exchange acts as `swap`. -/
theorem exchange_apply (c : Certificate ports) (value : Fin sourceWidth ⊕ Fin storageWidth) :
    exchange ports c value = swap ports value := rfl

def permutation (c : Certificate ports) : Equiv.Perm (Fin (sourceWidth + storageWidth)) :=
  (finSumFinEquiv.symm.trans (exchange ports c)).trans
    ((Equiv.sumComm _ _).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm storageWidth sourceWidth))))

def selected (i : Fin sourceWidth) : Fin (sourceWidth + storageWidth) :=
  finCongr (Nat.add_comm storageWidth sourceWidth) (PartialLogicalShadow.selection ports i)

theorem placed (c : Certificate ports) (i : Fin sourceWidth) :
    permutation ports c (i.castAdd storageWidth) = selected ports i := by
  cases hi : ports i <;>
    simp [permutation, exchange_apply, swap, selected,
      PartialLogicalShadow.selection, hi, Equiv.trans_apply, finSumFinEquiv]

theorem hidden_placed (c : Certificate ports) (slot : Fin storageWidth) :
    permutation ports c (slot.natAdd sourceWidth) =
      finCongr (Nat.add_comm storageWidth sourceWidth)
        (match reverse ports slot with
        | some i => i.natAdd storageWidth
        | none => slot.castAdd sourceWidth) := by
  cases hr : reverse ports slot <;>
    simp [permutation, exchange_apply, swap, hr, Equiv.trans_apply, finSumFinEquiv]

def layout (c : Certificate ports) : LogicalSubsystem.Certificate (selected ports) :=
  ⟨permutation ports c, placed ports c⟩

#verify_clean reverse_sound
#verify_clean reverse_complete
#verify_clean involutive
#verify_clean exchange
#verify_clean placed
#verify_clean hidden_placed
#verify_clean layout

end FormalRV.Compile.PartialLogicalSwap
