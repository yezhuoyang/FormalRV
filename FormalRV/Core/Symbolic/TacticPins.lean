import FormalRV.Core.Symbolic.Tactics
import FormalRV.Verifier.ProofGate

/-!
# Pins for the symbolic arithmetic tactics and the four pilot twins

This module exercises the tactics `nexpr_eq`, `nexpr_le` and `nexpr_prep` on elementary shapes and
restates, as standalone twins, the arithmetic of the four pilot proofs of
`docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` Phase 2 (`HoareUnloop3StepCells`, `HoareUnloop3HalfCells`,
`HoareTailRow`, `OnePrime`), over the same value map `v : String → Nat` with the width definitions
copied from the originals, which it does not import or change. The twins are `band_width_split`,
`hb3`, `hb7`, `hb10`, `trip_room`, `relStride_split` and `toffL3_value`, each proved by the tactics
and checked by `#verify_clean` to add no axiom.
-/

namespace FormalRV.Core.Symbolic.TacticPins

/-! ## §1 The tactics on elementary shapes -/

example (a b : Nat) : a + b = b + a := by nexpr_eq
example (a b c : Nat) : a * (b + c) = a * b + a * c := by nexpr_eq
example (a b : Nat) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by nexpr_eq
example (a b : Nat) : a + b - b = a := by nexpr_eq
example (a b c : Nat) : a - b - c = a - (b + c) := by nexpr_eq
example (w : Nat) : 2 ^ (w + 1) = 2 * 2 ^ w := by nexpr_eq
example (w : Nat) : 2 ^ w * 2 ^ w = 2 ^ (2 * w) := by nexpr_eq
example (rec n : Nat) : 1 - (1 - (rec + n + 1)) = 1 := by nexpr_eq
example (v : String → Nat) :
    v "cb" + (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + v "ell"
      = v "ell" + (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + v "cb" := by nexpr_eq

example (a b : Nat) : a ≤ a + b := by nexpr_le
example (a b : Nat) : a < a + b + 1 := by nexpr_le
example (a b : Nat) : a * b ≤ 2 * a * b + a := by nexpr_le
example (v : String → Nat) : v "cb" + 3 ≥ v "cb" := by nexpr_le

-- `nexpr_prep` turns a monus goal that `omega` cannot see through into one it can.
example (w : Nat) (h : 1 ≤ w) : 2 ^ w - w - 1 + w + 1 = 2 ^ w := by
  nexpr_prep
  omega

/-! ## §2 The pilot twins -/

/-! ### Twin 1 — the offset equations of a record band

From `Audit/Gidney2025/Semantic/Loops/Unloop3/Composition/HoareUnloop3StepCells.lean`, which cuts a
record band into eleven sub-bands with ten offset equations `hb1 … hb10`, each proved by
`unfold …; omega`. The definitions, including the offsets `release`, `fixup` and `records`, are
copied from that file. -/

def bandWidth (v : String → Nat) : Nat :=
  2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + 5 * v "ell" + 5 + 2 * (2 ^ v "w3" - v "w3" - 1)
def lkRecords (v : String → Nat) : Nat := 2 ^ (2 * v "w3") - 2 * v "w3" - 1
def relW (v : String → Nat) : Nat := 2 ^ v "w3" - v "w3" - 1
def release (v : String → Nat) : Nat := v "cb" + lkRecords v
def fixup (v : String → Nat) : Nat := release v + 2 * v "ell" + 1
def records (v : String → Nat) : Nat := release v + lkRecords v

/-- the band's width is the sum of the eleven sub-band widths, in the original's association -/
theorem band_width_split (v : String → Nat) :
    bandWidth v = lkRecords v + (v "ell" + ((v "ell" + 1) + (v "ell" + (1 + (1 + (lkRecords v +
      ((v "ell" + 1) + ((v "ell" + 1) + (relW v + relW v))))))))) := by
  unfold bandWidth lkRecords relW; nexpr_eq

theorem hb3 (v : String → Nat) :
    release v + 2 * v "ell" + 1 = v "cb" + lkRecords v + v "ell" + (v "ell" + 1) := by
  unfold release; nexpr_eq

theorem hb7 (v : String → Nat) :
    records v + 3 * v "ell" + 3 =
      v "cb" + lkRecords v + v "ell" + (v "ell" + 1) + v "ell" + 1 + 1 + lkRecords v := by
  unfold records release; nexpr_eq

theorem hb10 (v : String → Nat) :
    records v + 5 * v "ell" + 5 + relW v = v "cb" + lkRecords v + v "ell" +
      (v "ell" + 1) + v "ell" + 1 + 1 + lkRecords v + (v "ell" + 1) + (v "ell" + 1) + relW v := by
  unfold records release; nexpr_eq

/-! ### Twin 2 — the room for one trip's record window

From `Audit/Gidney2025/Semantic/Loops/Unloop3/Composition/HoareUnloop3HalfCells.lean`: a trip's
record window lies inside `recTop` when the caller's `requires` says that the whole band does. The
original rewrites with six equations and calls `omega`, once per conjunct in both `cases high`
branches. -/
theorem trip_room (w : String → Nat) (k2 : Nat) (hk2 : k2 < w "W3b")
    (hband : w "cb" + w "W3b" * bandWidth w ≤ w "recTop") :
    w "cb" + k2 * bandWidth w + bandWidth w ≤ w "recTop" := by
  have hmul := Nat.mul_le_mul_right (bandWidth w) (show k2 + 1 ≤ w "W3b" from hk2)
  nexpr_prep
  omega

/-! ### Twin 3 — `relStride_split`
`Audit/Gidney2025/Semantic/Composition/Tail/HoareTailRow.lean`.  The original injects two
`Nat.lt_two_pow_self` facts by hand, unfolds, and calls `omega`.  `nexpr_prep` injects them. -/
def relStride (v : String → Nat) : Nat :=
  2 ^ (v "w1" / 2) + 2 ^ (v "w1" - v "w1" / 2) - v "w1" - 2

theorem relStride_split (v : String → Nat) (h1 : 1 ≤ v "w1" / 2) (h2 : 1 ≤ v "w1" - v "w1" / 2) :
    relStride v = (2 ^ (v "w1" / 2) - v "w1" / 2 - 1)
      + (2 ^ (v "w1" - v "w1" / 2) - (v "w1" - v "w1" / 2) - 1) := by
  unfold relStride
  nexpr_prep
  omega

/-! ### Twin 4 — the loop-3 Toffoli count

From `Audit/Gidney2025/Resource/Logical/Gadgets/OnePrime.lean`: the ℕ identity between the loop-3
Toffoli count as the `.prog` file writes it and the factored form. -/
theorem toffL3_value (w3 W3a W3b e : Nat) :
    2 ^ (2 * w3) - 2 * w3 - 1 + (W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))
      = (2 ^ (2 * w3) - 2 * w3 - 1) * (1 + (W3a - 2) * W3b)
        + 2 * (W3a - 2) * W3b * (e + 1) := by
  nexpr_eq

/-! The tactic route adds no axiom: every twin is verification-clean. -/
#verify_clean band_width_split
#verify_clean hb3
#verify_clean hb7
#verify_clean hb10
#verify_clean trip_room
#verify_clean relStride_split
#verify_clean toffL3_value

end FormalRV.Core.Symbolic.TacticPins
