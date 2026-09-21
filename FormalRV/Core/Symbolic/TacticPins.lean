/-
  FormalRV.Core.Symbolic.TacticPins — the three tactics on the shapes the audit proofs contain,
  and the four PILOT TWINS of `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` Phase 2.

  ⚠ THE TWINS ARE STANDALONE RESTATEMENTS, NOT IMPORTS.  The four pilot modules
  (`HoareUnloop3StepCells`, `HoareUnloop3HalfCells`, `HoareTailRow`, `OnePrime`) sit at the top
  of the Gidney semantic lane, which is not built in this cache and costs hours to build; so
  each twin restates the ORIGINAL'S ARITHMETIC over the same value map `v : String → Nat`, with
  the width definitions copied verbatim from the original file (cited at each twin).  The
  originals are untouched (plan §2.8, G4).  A lane owner who wants the shorter proof imports
  `FormalRV.Core.Symbolic.Tactics` and replaces the script, nothing else.

  Line counts, original proof script → twin, are recorded in the plan's §8 log.
-/
import FormalRV.Core.Symbolic.Tactics
import FormalRV.Verifier.ProofGate

namespace FormalRV.Symbolic.TacticPins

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

/-! ### Twin 1 — `band_split`'s offset equations
`Audit/Gidney2025/Semantic/Loops/Unloop3/Composition/HoareUnloop3StepCells.lean:242-294`.
The original cuts a record band into eleven sub-bands with ten hand-written offset equations
`hb1 … hb10`, each proved by `unfold …; omega`.  Definitions copied from that file (`:47-51,
:200`, and the `release`/`fixup`/`records` offsets it defines). -/

def bandWidth (v : String → Nat) : Nat :=
  2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + 5 * v "ell" + 5 + 2 * (2 ^ v "w3" - v "w3" - 1)
def lkRecords (v : String → Nat) : Nat := 2 ^ (2 * v "w3") - 2 * v "w3" - 1
def relW (v : String → Nat) : Nat := 2 ^ v "w3" - v "w3" - 1
def release (v : String → Nat) : Nat := v "cb" + lkRecords v
def fixup (v : String → Nat) : Nat := release v + 2 * v "ell" + 1
def records (v : String → Nat) : Nat := release v + lkRecords v

/-- the band's width IS the sum of the eleven sub-band widths, in the original's association -/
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

/-! ### Twin 2 — `trip_req`'s room conjunct
`Audit/Gidney2025/Semantic/Loops/Unloop3/Composition/HoareUnloop3HalfCells.lean:302-304`.
The original: `show <the offset expression>; rw [hbw', hrb, hW3a, hW3b, hw'cb, hrt]; omega`, once
per conjunct, in both `cases high` branches.  The shape: a trip's record window sits inside
`recTop` when the caller's `requires` says the whole band does. -/
theorem trip_room (w : String → Nat) (k2 : Nat) (hk2 : k2 < w "W3b")
    (hband : w "cb" + w "W3b" * bandWidth w ≤ w "recTop") :
    w "cb" + k2 * bandWidth w + bandWidth w ≤ w "recTop" := by
  have hmul := Nat.mul_le_mul_right (bandWidth w) (show k2 + 1 ≤ w "W3b" from hk2)
  nexpr_prep
  omega

/-! ### Twin 3 — `relStride_split`
`Audit/Gidney2025/Semantic/Composition/HoareTailRow.lean:74-81`.  The original injects two
`Nat.lt_two_pow_self` facts by hand, unfolds, and calls `omega`.  `nexpr_prep` injects them. -/
def relStride (v : String → Nat) : Nat :=
  2 ^ (v "w1" / 2) + 2 ^ (v "w1" - v "w1" / 2) - v "w1" - 2

theorem relStride_split (v : String → Nat) (h1 : 1 ≤ v "w1" / 2) (h2 : 1 ≤ v "w1" - v "w1" / 2) :
    relStride v = (2 ^ (v "w1" / 2) - v "w1" / 2 - 1)
      + (2 ^ (v "w1" - v "w1" / 2) - (v "w1" - v "w1" / 2) - 1) := by
  unfold relStride
  nexpr_prep
  omega

/-! ### Twin 4 — `toffL3_app_value`'s arithmetic
`Audit/Gidney2025/Resource/Logical/Gadgets/OnePrime.lean:705-740`.  The original's ℂ-side
`valN` chain evaluates the `define` body; the ℕ identity underneath it — the loop-3 Toffoli
count as the `.prog` writes it against the count the lane's `l3Total` computes — is this. -/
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

end FormalRV.Symbolic.TacticPins
