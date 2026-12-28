import FormalRV.Descent.Passes.Admit.AdmitTactics

/-!
# Preconditions of the shared arithmetic gadgets

What the gadgets shared by several programs ask of their wires and records: `Q` is the quantum width
(every gate and measured qubit lies below it) and `D` the data width (every record lies in
`[Q, D)`). The admission contracts of GidneyEkera2021, Gidney2025, CainXu2026 and Zhou2025 name
them.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.Admission

open FormalRV.Descent.Passes.Admission (Disj)

/-- A position register's `j`-th wire: `segStride` per segment of `segLen`, `posStride` within. -/
def pos (pb ps sl ss j : Nat) : Nat := pb + ss * (j / sl) + ps * (j % sl)

/-- One address zone: address, ancilla, and the two phase-product registers. -/
def zone (w : Nat) : Nat := 2 * w + 2 ^ (w / 2) + 2 ^ (w - w / 2)

variable (Q D : Nat)

/-- Three distinct wires below `Q`. -/
def preCell (a b c : Nat) : Prop := a < Q ∧ b < Q ∧ c < Q ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- An `n`-wire accumulator and an adder scratch of `n + 1` wires, disjoint. -/
def preAdder (n acc add : Nat) : Prop := acc + n ≤ Q ∧ add + n + 1 ≤ Q ∧ Disj acc n add (n + 1)

/-- An `n`-wire scratch and a control wire off it. -/
def preMasked (ctrl add n : Nat) : Prop := add + n ≤ Q ∧ ctrl < Q ∧ Disj ctrl 1 add n

/-- Two strided registers of `n` wires, distinct wire by wire. -/
def preCascade (n cs cb ts tb : Nat) : Prop :=
  ∀ i < n, cb + cs * i < Q ∧ tb + ts * i < Q ∧ cb + cs * i ≠ tb + ts * i

/-- Multiply-accumulate: the adder's registers, and a source register off the scratch. -/
def preMulAcc (bits src acc add : Nat) : Prop :=
  preAdder Q bits acc add ∧ src + bits ≤ Q ∧ Disj src bits add bits

/-- The same with only the low `low` wires of the source. -/
def preMulAccLow (bits low src acc add : Nat) : Prop :=
  preAdder Q bits acc add ∧ src + low ≤ Q ∧ Disj src low add bits

/-- Multiplication from the low part of `reg`, off the accumulator and the scratch. -/
def preMulFromLow (bits low reg acc add : Nat) : Prop :=
  low ≤ bits ∧ preAdder Q bits acc add ∧ reg + bits ≤ Q ∧ Disj reg bits add (bits + 1) ∧
    Disj reg bits acc bits

/-- Copying window `j` of `w` wires to the address at `ab`. -/
def preCopy (w yb j ab : Nat) : Prop := yb + j * w + w ≤ Q ∧ ab + w ≤ Q ∧ Disj (yb + j * w) w ab w

/-- A phase product of `k` address wires into `2 ^ k` wires. -/
def prePP (k ab pp : Nat) : Prop := 1 ≤ k ∧ pp + 2 ^ k ≤ Q ∧ ab + k ≤ Q ∧ Disj ab k pp (2 ^ k)

/-- Its measured release, with `2 ^ k - k - 1` records. -/
def prePPR (k ab pp cb : Nat) : Prop :=
  pp + 2 ^ k ≤ Q ∧ ab + k ≤ Q ∧ Disj ab k pp (2 ^ k) ∧ Q ≤ cb ∧ cb + (2 ^ k - k - 1) ≤ D

/-- The two phase-product registers of a split address, disjoint. -/
def preFlips (kL kH lo hi : Nat) : Prop :=
  lo + 2 ^ kL ≤ Q ∧ hi + 2 ^ kH ≤ Q ∧ Disj lo (2 ^ kL) hi (2 ^ kH)

/-- The phase flips on them, with `W` records. -/
def preParity (W kL kH lo hi cb : Nat) : Prop := preFlips Q kL kH lo hi ∧ Q ≤ cb ∧ cb + W ≤ D

attribute [admission] pos zone preCell preAdder preMasked preCascade preMulAcc preMulAccLow
  preMulFromLow preCopy prePP prePPR preFlips preParity

end FormalRV.Audit.SharedGadgets.Admission
