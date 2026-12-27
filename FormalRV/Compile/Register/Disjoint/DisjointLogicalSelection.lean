import FormalRV.Compile.Register.Logical.LogicalSubsystem

/-!
# Common register decomposition from two disjoint wire selections

This module generates one register decomposition from two disjoint injective wire selections. The
combined selection `combine` is injective (`injective`) and fits in the register (`capacity`);
`positions` and `generate` build the logical-subsystem layout, which includes every selected wire and a
complete spectator complement. `left_wire` and `right_wire` state that the layout places each selected
wire where its selection says.
-/

namespace FormalRV.Compile.DisjointLogicalSelection

variable {left right width : Nat} (p : Fin left → Fin width) (q : Fin right → Fin width)

def combine : Fin (left + right) → Fin width :=
  Sum.elim p q ∘ finSumFinEquiv.symm

theorem injective (hp : Function.Injective p) (hq : Function.Injective q)
    (disjoint : ∀ i j, p i ≠ q j) : Function.Injective (combine p q) := by
  have hs : Function.Injective (Sum.elim p q) := by
    intro i j he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hp he)
      | inr j => exact False.elim (disjoint i j he)
    | inr i =>
      cases j with
      | inl j => exact False.elim (disjoint j i he.symm)
      | inr j => exact congrArg Sum.inr (hq he)
  exact hs.comp finSumFinEquiv.symm.injective

theorem capacity (hp : Function.Injective p) (hq : Function.Injective q)
    (disjoint : ∀ i j, p i ≠ q j) : left + right ≤ width := by
  simpa only [Fintype.card_fin] using!
    Fintype.card_le_of_injective _ (injective p q hp hq disjoint)

def positions (hp : Function.Injective p) (hq : Function.Injective q)
    (disjoint : ∀ i j, p i ≠ q j) :
    Fin (left + right) → Fin (left + right + (width - (left + right))) :=
  (finCongr (Nat.add_sub_of_le (capacity p q hp hq disjoint))).symm ∘ combine p q

def generate (hp : Function.Injective p) (hq : Function.Injective q)
    (disjoint : ∀ i j, p i ≠ q j) :
    LogicalSubsystem.Certificate (positions p q hp hq disjoint) :=
  (LogicalSubsystem.generate (positions p q hp hq disjoint)).get
    ((LogicalSubsystem.generate_complete _).mpr
      ((finCongr _).symm.injective.comp (injective p q hp hq disjoint)))

theorem left_wire (hp : Function.Injective p) (hq : Function.Injective q)
    (disjoint : ∀ i j, p i ≠ q j) (i : Fin left) :
    ((generate p q hp hq disjoint).permutation
      ((i.castAdd right).castAdd (width - (left + right)))).val = (p i).val := by
  rw [(generate p q hp hq disjoint).placed]
  simp [positions, combine]

theorem right_wire (hp : Function.Injective p) (hq : Function.Injective q)
    (disjoint : ∀ i j, p i ≠ q j) (i : Fin right) :
    ((generate p q hp hq disjoint).permutation
      ((i.natAdd left).castAdd (width - (left + right)))).val = (q i).val := by
  rw [(generate p q hp hq disjoint).placed]
  simp [positions, combine]

#verify_clean injective
#verify_clean capacity
#verify_clean generate
#verify_clean left_wire
#verify_clean right_wire

end FormalRV.Compile.DisjointLogicalSelection
