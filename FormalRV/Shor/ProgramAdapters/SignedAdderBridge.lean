import FormalRV.Shor.ProgramAdapters.SignedMixedChain
import FormalRV.Arithmetic.RippleCarryAdder.PropagationReverse.ApplyNatBridge
import FormalRV.Shor.ProgramAdapters.GE2021.StraightLineLeafSemantics

/-!
# ★★★★★★ THE ADDER BRIDGE — the frozen cells ARE the verified ripple-carry cells

## Why this is a bridge and not a specification

`gidneyFirst`, `gidneyInterior` and `gidneyLast` had no closed-form spec on the G25 side, and the
obvious move was to write three.  Grepping first found that the work already exists, in a directory
this layer had never referenced: `FormalRV/Arithmetic/RippleCarryAdder/`.

    read_idx i = 3i      target_idx i = 3i+1      carry_idx i = 3i+2

    gidney_adder_bit_step_faithful_first      = CCX 0 1 2 ⨾ CX 2 3 ⨾ CX 2 4
    gidney_adder_bit_step_faithful_interior i = CCX 3i (3i+1) (3i+2) ⨾ CX (3(i-1)+2) (3i+2)
                                                 ⨾ CX (3i+2) 3(i+1) ⨾ CX (3i+2) (3(i+1)+1)
    gidney_adder_bit_step_faithful_last     i = CCX 3i (3i+1) (3i+2) ⨾ CX (3(i-1)+2) (3i+2)

These are the frozen bodies, gate for gate and index for index.  And each already has its `applyNat`
action pinned to a closed-form post-state (`…_applyNat`, all `rfl`), plus whole-cascade versions
(`gidney_adder_forward_with_propagation_applyNat`).

⇒ the remaining work is to IDENTIFY the two, not to re-derive the arithmetic.  §1 does that.

## ⚠ THE BOUNDARY, FOUND NUMERICALLY BEFORE ANY OF THIS WAS PROVED

`.recycle_design/validate_gidney_adder_cells.py` fixed the specs first and checked them exhaustively
(32/32 for `first`; 64/64 for `interior`/`last` at `i ∈ {1,2}`; a deliberately wrong spec fails
16/32, so the harness discriminates).  It also found this:

`3*(i-1)+2` is **`Nat`** subtraction.  At `i = 0` it truncates to `2 = 3i+2`, so the incoming-carry
`CX` has CONTROL = TARGET, and `Gate.applyNat (CX a a) = xor (f a) (f a) = false` CLEARS the wire.

* `gidneyInterior` is safe — its only call site guards it: `ite (nz i) (gidneyInterior i) (gidneyFirst)`
  (`GidneyPrograms.lean:98`).
* **`gidneyLast` is not.**  `gidneyForward n = gidneyForwardProp (n-1) ⨾ gidneyLast (n-1)`
  (`GidneyPrograms.lean:102`) has NO guard, so at `n ≤ 1` it fires `gidneyLast 0`, which destroys the
  carry the `CCX` just computed: carry-out `0` where it should be `a ∧ b`.

§3 records that as a theorem.  Note the existing `…_applyNat` lemmas remain TRUE at `i = 0` — the
post-state definitions carry the same truncation — so this is a defect in the ARITHMETIC reading of
`gidneyForward` at `n ≤ 1`, not in the imported lemmas.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Arithmetic
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE IDENTIFICATION -/

/-- `gidneyFirst`'s gate, as the G25 layer already defines it
(`GE2021/StraightLineLeafSemantics.lean:205`). -/
def gidneyFirstGate : Gate := Gate.seq (Gate.seq (Gate.CCX 0 1 2) (Gate.CX 2 3)) (Gate.CX 2 4)

/-- `gidneyInterior i`'s gate, transcribed from the frozen body (`GidneyPrograms.lean:86-92`). -/
def gidneyInteriorGate (i : Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (Gate.seq (Gate.CCX (3 * i) (3 * i + 1) (3 * i + 2))
        (Gate.CX (3 * (i - 1) + 2) (3 * i + 2)))
      (Gate.CX (3 * i + 2) (3 * (i + 1))))
    (Gate.CX (3 * i + 2) (3 * (i + 1) + 1))

/-- `gidneyLast i`'s gate, transcribed from the frozen body (`GidneyPrograms.lean:93-94`). -/
def gidneyLastGate (i : Nat) : Gate :=
  Gate.seq (Gate.CCX (3 * i) (3 * i + 1) (3 * i + 2))
    (Gate.CX (3 * (i - 1) + 2) (3 * i + 2))

/-- **★★★★★★ THE FROZEN FIRST CELL IS THE VERIFIED FIRST CELL.** -/
theorem gidneyFirstGate_eq : gidneyFirstGate = gidney_adder_bit_step_faithful_first := rfl

/-- **★★★★★★ THE FROZEN INTERIOR CELL IS THE VERIFIED INTERIOR CELL.** -/
theorem gidneyInteriorGate_eq (i : Nat) :
    gidneyInteriorGate i = gidney_adder_bit_step_faithful_interior i := rfl

/-- **★★★★★★ THE FROZEN LAST CELL IS THE VERIFIED LAST CELL.** -/
theorem gidneyLastGate_eq (i : Nat) :
    gidneyLastGate i = gidney_adder_bit_step_faithful_last i := rfl

/-! ## §2. ★★★★★★ THE SPECS, INHERITED

Nothing is re-derived: each is the imported `…_applyNat` lemma transported across §1. -/

/-- **★★★★★ `gidneyFirst`'s closed-form action** — the verified first-bit post-state. -/
theorem gidneyFirst_applyNat (f : Nat → Bool) :
    Gate.applyNat gidneyFirstGate f = gidney_first_bit_post_state f := by
  rw [gidneyFirstGate_eq]
  exact gidney_adder_bit_step_faithful_first_applyNat f

/-- **★★★★★ `gidneyInterior i`'s closed-form action.** -/
theorem gidneyInterior_applyNat (i : Nat) (f : Nat → Bool) :
    Gate.applyNat (gidneyInteriorGate i) f = gidney_bit_step_faithful_post_state i f := by
  rw [gidneyInteriorGate_eq]
  exact gidney_adder_bit_step_faithful_interior_applyNat i f

/-- **★★★★★ `gidneyLast i`'s closed-form action.** -/
theorem gidneyLast_applyNat (i : Nat) (f : Nat → Bool) :
    Gate.applyNat (gidneyLastGate i) f = gidney_last_bit_post_state i f := by
  rw [gidneyLastGate_eq]
  exact gidney_adder_bit_step_faithful_last_applyNat i f

/-! ## §3. ⚠★★★★★★ THE `i = 0` BOUNDARY — the numerical finding, as theorems -/

/-- **⚠ THE INCOMING-CARRY `CX` SELF-COLLIDES AT `i = 0`.**

`3*(0-1)+2 = 2 = 3*0+2` in `Nat`, so control and target coincide.  This is the root of the defect and
it is a fact about `Nat` truncation, checkable by `rfl`. -/
theorem carry_cx_self_collides_at_zero : 3 * (0 - 1) + 2 = 3 * 0 + 2 := rfl

/-- **⚠★★★★★★ `gidneyLast 0` DESTROYS THE CARRY IT JUST COMPUTED.**

On a clean ancilla with both addend bits set, the `CCX` writes `1` into wire 2 and the self-`CX` then
clears it.  The carry-out is `0` where a 1-bit adder's should be `a ∧ b = 1`.

⇒ `gidneyForward n` is correct only for `n ≥ 2`, and `GidneyPrograms.lean:102` does NOT guard it —
unlike `gidneyForwardProp`, whose `ite (nz i)` sends `i = 0` to `gidneyFirst`. -/
theorem gidneyLast_zero_destroys_the_carry :
    Gate.applyNat (gidneyLastGate 0) (fun q => decide (q = 0 ∨ q = 1)) 2 = false := by
  simp [gidneyLastGate, Gate.applyNat, update]

/-- …and the same cell at `i = 1` KEEPS its carry, so the failure is attributable to the index and to
nothing else: same gate template, same input pattern, opposite answers. -/
theorem gidneyLast_one_keeps_the_carry :
    Gate.applyNat (gidneyLastGate 1) (fun q => decide (q = 3 ∨ q = 4)) 5 = true := by
  simp [gidneyLastGate, Gate.applyNat, update]

/-- **★ THE GUARD ON `gidneyInterior` IS REAL** — `gidneyForwardProp`'s body dispatches `i = 0` to
`gidneyFirst`, which is why the interior cell never sees the degenerate index.  Recorded so the
asymmetry between the two call sites is visible at the bridge. -/
theorem interior_is_guarded_but_last_is_not :
    (envD.find "gidneyForwardProp").map (·.body)
      = some (Circ.forRange "i" (.lit 0) (.var "m")
          (Circ.ite (GPred.nonzero (.var "i"))
            (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM) (Circ.call "gidneyFirst" [] MapExpr.idM)))
    ∧ (envD.find "gidneyForward").map (·.body)
      = some (Circ.seq (Circ.call "gidneyForwardProp" [.sub (.var "n") (.lit 1)] MapExpr.idM)
          (Circ.call "gidneyLast" [.sub (.var "n") (.lit 1)] MapExpr.idM)) := by
  refine ⟨rfl, rfl⟩

/-! ## §4. NON-VACUITY -/

/-- NON-VACUITY: the inherited spec is not the identity — the first cell really writes a carry. -/
theorem gidneyFirst_spec_is_not_the_identity :
    gidney_first_bit_post_state (fun _ => true) 2 = false := by
  rw [← gidneyFirst_applyNat]
  simp [gidneyFirstGate, Gate.applyNat, update]

/-- …and the interior cell's spec moves a wire too, at a guarded index. -/
theorem gidneyInterior_spec_is_not_the_identity :
    gidney_bit_step_faithful_post_state 1 (fun q => decide (q = 3 ∨ q = 4)) 5 = true := by
  rw [← gidneyInterior_applyNat]
  simp [gidneyInteriorGate, Gate.applyNat, update]

#verify_clean gidneyFirstGate_eq
#verify_clean gidneyInteriorGate_eq
#verify_clean gidneyLastGate_eq
#verify_clean gidneyFirst_applyNat
#verify_clean gidneyInterior_applyNat
#verify_clean gidneyLast_applyNat
#verify_clean carry_cx_self_collides_at_zero
#verify_clean gidneyLast_zero_destroys_the_carry
#verify_clean gidneyLast_one_keeps_the_carry
#verify_clean interior_is_guarded_but_last_is_not
#verify_clean gidneyFirst_spec_is_not_the_identity
#verify_clean gidneyInterior_spec_is_not_the_identity


/-! ## §5. ★★★★★★ THE CHAIN, END TO END — frozen `envD` body ⇒ verified adder post-state

⚠ REUSE: the three bodies as `Circ` ALREADY EXIST (`GE2021/StraightLineLeafSemantics.lean:50-76`),
already pinned to the frozen library by `rfl` (`the_four_are_library`).  I was about to redefine them.
The ONLY link that was missing is `toGate?`. -/

/-- The frozen `envD` bodies are the `…L` circuits — the same `rfl` anchor `the_four_are_library`
gives against `gidneyGadgets`, restated against `envD` so this layer can use it. -/
theorem adder_cells_are_envD :
    (envD.find "gidneyFirst").map (·.body) = some gidneyFirstL
    ∧ (envD.find "gidneyInterior").map (·.body) = some gidneyInteriorL
    ∧ (envD.find "gidneyLast").map (·.body) = some gidneyLastL :=
  ⟨rfl, rfl, rfl⟩

/-- ★ THE MISSING LINK: each frozen body translates to its transcribed gate. -/
theorem gidneyFirstL_toGate : gidneyFirstL.toGate? [] [] = some gidneyFirstGate := rfl

theorem gidneyInteriorL_toGate (i : Nat) :
    gidneyInteriorL.toGate? [("i", i)] [] = some (gidneyInteriorGate i) := rfl

theorem gidneyLastL_toGate (i : Nat) :
    gidneyLastL.toGate? [("i", i)] [] = some (gidneyLastGate i) := rfl

/-- **★★★★★★ THE WHOLE CHAIN FOR THE INTERIOR CELL, IN ONE STATEMENT.**

frozen `envD` body ⇒ `gidneyInteriorL` ⇒ `toGate?` ⇒ transcribed gate ⇒ VERIFIED adder cell ⇒
closed-form post-state.  Every arrow is a theorem; none of the arithmetic is re-derived here. -/
theorem gidneyInterior_frozen_to_spec (i : Nat) (f : Nat → Bool) :
    (envD.find "gidneyInterior").map (·.body) = some gidneyInteriorL
      ∧ gidneyInteriorL.toGate? [("i", i)] [] = some (gidneyInteriorGate i)
      ∧ gidneyInteriorGate i = gidney_adder_bit_step_faithful_interior i
      ∧ Gate.applyNat (gidneyInteriorGate i) f = gidney_bit_step_faithful_post_state i f :=
  ⟨rfl, rfl, gidneyInteriorGate_eq i, gidneyInterior_applyNat i f⟩

/-- …and for the last cell, where the `i = 0` boundary lives. -/
theorem gidneyLast_frozen_to_spec (i : Nat) (f : Nat → Bool) :
    (envD.find "gidneyLast").map (·.body) = some gidneyLastL
      ∧ gidneyLastL.toGate? [("i", i)] [] = some (gidneyLastGate i)
      ∧ gidneyLastGate i = gidney_adder_bit_step_faithful_last i
      ∧ Gate.applyNat (gidneyLastGate i) f = gidney_last_bit_post_state i f :=
  ⟨rfl, rfl, gidneyLastGate_eq i, gidneyLast_applyNat i f⟩

/-- …and for the first cell. -/
theorem gidneyFirst_frozen_to_spec (f : Nat → Bool) :
    (envD.find "gidneyFirst").map (·.body) = some gidneyFirstL
      ∧ gidneyFirstL.toGate? [] [] = some gidneyFirstGate
      ∧ gidneyFirstGate = gidney_adder_bit_step_faithful_first
      ∧ Gate.applyNat gidneyFirstGate f = gidney_first_bit_post_state f :=
  ⟨rfl, rfl, gidneyFirstGate_eq, gidneyFirst_applyNat f⟩

#verify_clean adder_cells_are_envD
#verify_clean gidneyFirstL_toGate
#verify_clean gidneyInteriorL_toGate
#verify_clean gidneyLastL_toGate
#verify_clean gidneyInterior_frozen_to_spec
#verify_clean gidneyLast_frozen_to_spec
#verify_clean gidneyFirst_frozen_to_spec

end FormalRV.Shor.ProgramAdapters.SignedBasis
