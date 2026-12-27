import FormalRV.QParamSpecSys.Materialize.ParameterScope

/-!
# Fresh coordinates for nested allocation frames

This module gives fresh coordinates for arbitrary nested allocation frames. A `Shape` has a
`Shape.width` and `Position`s, and `offset` and `address` place them (`offset_lt`, `offset_injective`,
`address_bounds`, `address_injective`, `separate_frames`, `distinct_writes`). Widths and repetition
counts are unrestricted natural numbers, so these rules apply after any parameter valuation, including
zero-sized bodies. A frame is a namespace reservation, not a live qubit count, and releasing an
allocation does not make its SSA identity fresh again.
-/
namespace FormalRV.QParamSpecSys.SSAFrames
set_option autoImplicit false

inductive Shape where
  | slots (width : Nat)
  | append (left right : Shape)
  | iterations (count : Nat) (body : Shape)

def Shape.width : Shape → Nat
  | .slots width => width
  | .append left right => left.width + right.width
  | .iterations count body => count * body.width

/-- A distinct source occurrence includes every enclosing call/loop coordinate. -/
def Position : Shape → Type
  | .slots width => Fin width
  | .append left right => Sum (Position left) (Position right)
  | .iterations count body => Fin count × Position body

def offset : (shape : Shape) → Position shape → Nat
  | .slots _, i => i.val
  | .append left _, .inl i => offset left i
  | .append left right, .inr i => left.width + offset right i
  | .iterations _ body, (i, p) => i.val * body.width + offset body p

theorem offset_lt (shape : Shape) (p : Position shape) : offset shape p < shape.width := by
  induction shape with
  | slots width => exact p.isLt
  | append left right il ir =>
    cases p with
    | inl p => have h := il p; simp only [offset, Shape.width]; omega
    | inr p => have h := ir p; simp only [offset, Shape.width]; omega
  | iterations count body ih =>
    obtain ⟨i, p⟩ := p
    have h := ih p
    have step := Nat.mul_le_mul_right body.width (show i.val + 1 ≤ count from i.isLt)
    simp only [offset, Shape.width]
    nlinarith

theorem slot_coordinates {width i j a b : Nat} (ha : a < width) (hb : b < width)
    (same : i * width + a = j * width + b) : i = j ∧ a = b := by
  have equal : i = j := by
    by_contra different
    rcases lt_or_gt_of_ne different with before | after
    · have step := Nat.mul_le_mul_right width (show i + 1 ≤ j from before)
      nlinarith
    · have step := Nat.mul_le_mul_right width (show j + 1 ≤ i from after)
      nlinarith
  exact ⟨equal, by simpa only [equal, Nat.add_left_cancel_iff] using! same⟩

/-- Arbitrarily nested frame placement cannot alias distinct dynamic occurrences. -/
theorem offset_injective (shape : Shape) : Function.Injective (offset shape) := by
  induction shape with
  | slots width => exact Fin.val_injective
  | append left right il ir =>
    intro p q same
    cases p with
    | inl p =>
      cases q with
      | inl q => exact congrArg Sum.inl (il same)
      | inr q => have h := offset_lt left p; simp only [offset] at same; omega
    | inr p =>
      cases q with
      | inl q => have h := offset_lt left q; simp only [offset] at same; omega
      | inr q =>
        simp only [offset, Nat.add_left_cancel_iff] at same
        exact congrArg Sum.inr (ir same)
  | iterations count body ih =>
    intro p q same
    obtain ⟨i, p⟩ := p
    obtain ⟨j, q⟩ := q
    obtain ⟨indices, inner⟩ := slot_coordinates (offset_lt body p) (offset_lt body q) same
    exact Prod.ext (Fin.ext indices) (ih inner)

def address (base : Nat) (shape : Shape) (p : Position shape) : Nat := base + offset shape p

theorem address_bounds (base : Nat) (shape : Shape) (p : Position shape) :
    base ≤ address base shape p ∧ address base shape p < base + shape.width := by
  have h := offset_lt shape p
  simp only [address]
  omega

theorem address_injective (base : Nat) (shape : Shape) :
    Function.Injective (address base shape) := by
  intro p q equal
  exact offset_injective shape (Nat.add_left_cancel equal)

/-- Sequential clients reserve separate namespaces even if physical lifetimes do not overlap. -/
theorem separate_frames {leftBase rightBase : Nat} {left right : Shape}
    (apart : leftBase + left.width ≤ rightBase) (p : Position left) (q : Position right) :
    address leftBase left p ≠ address rightBase right q := by
  have hp := address_bounds leftBase left p
  have hq := address_bounds rightBase right q
  omega

/-- Preserving unique source occurrences suffices for SSA, independently of execution order. -/
theorem distinct_writes (base : Nat) (shape : Shape) (occurrences : List (Position shape))
    (unique : occurrences.Nodup) : (occurrences.map (address base shape)).Nodup :=
  unique.map (address_injective base shape)

#verify_clean offset_lt
#verify_clean slot_coordinates
#verify_clean offset_injective
#verify_clean address_bounds
#verify_clean address_injective
#verify_clean separate_frames
#verify_clean distinct_writes
end FormalRV.QParamSpecSys.SSAFrames
