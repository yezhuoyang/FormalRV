import FormalRV.Shor.ProgramAdapters.SignedGateValue

/-!
# ★★★★★★ HOW MANY OF THE 42 `hval` OBLIGATIONS THE `Gate` ROUTE CAN CLOSE — measured, not estimated

`SignedGateValue.preparesMaskedState_of_gate` discharges `hclean` outright and reduces `hval` to a
`Gate.applyNat` statement.  The obvious next question is: **for how many of the 42 reachable gadgets
is that route available at all?**

This module answers it by computation over the frozen environment rather than by inspection, and
pins the answer with `#guard` so it cannot rot.

## THE ANSWER: 8 of 42 — and the other 34 are not a matter of effort

    straightLine bodies                     8 / 42
    applyNatDefined bodies                  8 / 42   (the same eight)
    basisDefined bodies                    14 / 42
    classicalFree bodies                   30 / 42

The eight are `cxCascade`, `gidneyFirst`, `gidneyInterior`, `gidneyLast`, `finalCxCascade`,
`powerProduct`, `loadConst`, `prepMaskedP`.

`Gate` is `{I, X, CX, CCX, seq}`.  It has no `H`, no `measure`, no `cif`, no `call` and no table
read.  The remaining 34 gadget bodies contain at least one of those — that is what carries the
paper's content — so **no amount of work makes the `Gate` route reach them.**  Closing their `hval`
requires a value statement on a rail that sees measurement, which is what `SignedRelease` and
`SignedReleaseKraus` are for; those are per-outcome-branch statements, not `Gate.applyNat` ones.

⚠ This CORRECTS an earlier claim in this repo's own notes that `applyNatDefined` holds for "exactly
two" of the 42 (`loadConstBody`, `prepMaskedPBody`).  The computed answer is **eight**.  The earlier
number came from counting the two sites where `applyNatDefined` is *used* as `rfl`, not from
evaluating it across `envD`.

## What is closed here

`straightLine_signed` harvests the eight: a `straightLine` `Circ` translates to a `Gate` whose
signed action has `σ = fun _ => false` and `π = Gate.applyNat`.  So for those gadgets `hclean` is
gone and `hval` is exactly their existing `Gate.applyNat` value theorem.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment

set_option autoImplicit false

/-! ## §1. THE CENSUS, PINNED

Computed over `envD`, the frozen gadget environment.  Each `#guard` is the compiled shadow of a
sentence in the header; if a gadget body changes, the build breaks rather than the prose going
stale. -/

-- ★ THE CEILING on the `Gate` route: 8 of the 42 reachable bodies are straight-line.
#guard (envD.filter (fun d => g25Reach.contains d.name && straightLine d.body)).length == 8
-- ★ …and exactly those eight are `applyNatDefined`, so the two fragments coincide here.
#guard (envD.filter (fun d => g25Reach.contains d.name && d.body.applyNatDefined)).length == 8
-- ★ THE NAMED EIGHT.
#guard (envD.filter (fun d => g25Reach.contains d.name && straightLine d.body)).map (·.name)
        == ["cxCascade", "gidneyFirst", "gidneyInterior", "gidneyLast", "finalCxCascade",
            "powerProduct", "loadConst", "prepMaskedP"]
-- ★ THE OTHER THIRTY-FOUR are outside it, and the totals agree with `Inline`'s own count of 42.
-- ⚠ 33 → 34 WHEN `gidneyModAddBackRec` ENTERED THE REACHABLE SET (41 → 42).  MEASURED, not
--   assumed: the `== 8` guard above still holds, so the new gadget is NOT straight-line, and
--   42 − 8 = 34.  The `basisDefined` (14) and `classicalFree` (30) guards below also still hold
--   unchanged, so the new gadget is in none of those fragments either.
#guard (envD.filter (fun d => g25Reach.contains d.name && !straightLine d.body)).length == 34
-- ★ CONTEXT: the wider fragments, for comparison.  `basisDefined` does NOT reject measure/cif,
--   which is why it is larger than the honest `applyNatDefined` set.
#guard (envD.filter (fun d => g25Reach.contains d.name && d.body.basisDefined)).length == 14
-- ⚠★★★★★ 29 → 30 WHEN THE `gidneyCompare` Z-BASIS RELEASE WAS REPAIRED.  `classicalFree` is a
--   SYNTACTIC test on `d.body`, and `gidneyCompare`'s body previously contained a literal
--   `Circ.mz` (= `.measure ⨾ .cif`).  That is now a reversible `CX` uncompute, so the gadget
--   newly qualifies.  ⚠ It is NOT measurement-free in effect — it still CALLS `gidneyMeasReverse`,
--   whose own carry releases remain Z-basis (the separately recorded measured-adder defect).
--   The census measures the body, not the call graph; do not read this 30 as "30 clean gadgets".
#guard (envD.filter (fun d => g25Reach.contains d.name && d.body.classicalFree)).length == 30
-- ★ NEGATIVE CONTROL — the census is not vacuously empty or vacuously full: a named gadget that
--   carries the paper's content is OUT, and a named leaf is IN.
#guard !(((envD.filter (fun d => straightLine d.body)).map (·.name)).contains "lookupPP")
#guard ((envD.filter (fun d => straightLine d.body)).map (·.name)).contains "cxCascade"

/-! ## §2. HARVESTING THE EIGHT -/

/-- **★★★★★ A STRAIGHT-LINE `Circ` HAS A SIGN-FREE SIGNED ACTION, WITH `π = Gate.applyNat`.**

`straightLine_translates` (`CircBaseComGateFragment.lean:370`) gives the `Gate`; `signed_of_gate`
gives the action.  For any gadget in the eight, this discharges `hclean` and leaves `hval` as
exactly its `Gate.applyNat` value theorem — the form the repo's contracts are already written in. -/
theorem straightLine_signed (dim : Nat) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat)
    (hwt : ∀ g, c.toGate? env aenv = some g → Gate.WellTyped dim (gateShift off g)) :
    ∃ g, c.toGate? env aenv = some g
      ∧ SignedBasisAction (Gate.toUCom dim (gateShift off g)) (fun _ => false)
          (Gate.applyNat (gateShift off g)) := by
  obtain ⟨g, hg⟩ := straightLine_translates aenv c hfrag env
  exact ⟨g, hg, signed_of_gate dim (gateShift off g) (hwt g hg)⟩

/-- …and the masked-state interface for such a gadget, with `hval` as the ONLY obligation.

⚠★★★★★ REPAIRED 2026-08-02.  This theorem previously took `c`, `hfrag` and `hg : c.toGate? … = some g`
as hypotheses and USED NONE OF THEM — its proof was `preparesMaskedState_of_gate` applied to `g`
alone.  So the `Circ` was decoration: it could have been deleted from the statement without weakening
it, and the theorem said nothing about any straight-line gadget body.  An adversarial audit caught it.

The repair is the standard one for this shape: move the translation into the CONCLUSION.  Now
`hfrag` is consumed (it is what produces `g` via `straightLine_translates`), and the statement is
genuinely about `c`. -/
theorem straightLine_preparesMaskedState (dim : Nat) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat)
    (hwt : ∀ g, c.toGate? env aenv = some g → Gate.WellTyped dim (gateShift off g))
    (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat) (V : Nat → Nat) (cc : ℂ)
    (hval : ∀ g, c.toGate? env aenv = some g →
      ∀ p ∈ Finset.range E ×ˢ Finset.range W,
        Gate.applyNat (gateShift off g) (enc p.1 p.2) = enc p.1 ((p.2 + V p.1) % M)) :
    ∃ g, c.toGate? env aenv = some g
      ∧ PreparesMaskedState (Gate.toUCom dim (gateShift off g)) enc E W M V cc := by
  obtain ⟨g, hg⟩ := straightLine_translates aenv c hfrag env
  exact ⟨g, hg,
    preparesMaskedState_of_gate dim (gateShift off g) (hwt g hg) enc E W M V cc (hval g hg)⟩

/-! ## §3. THE OBSTRUCTION FOR THE OTHER 34, AS A THEOREM

The census says 34 bodies are not straight-line.  Here is why that is structural rather than
incidental: `Gate` cannot express a Hadamard, and `lookupPP` — the gadget every windowed lookup in
the paper goes through — contains one after inlining. -/

/-- `Circ.toGate?` REFUSES a Hadamard, so no straight-line route can reach any gadget containing
one.  (`GateLang.lean`'s `Gate` is `{I, X, CX, CCX, seq}`.) -/
theorem toGate_refuses_H (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.H q).toGate? env aenv = none := rfl

/-- …and `straightLine` refuses it too, so the census's 34 really are outside §2 and not merely
unproved. -/
theorem straightLine_refuses_H (q : GExpr) : straightLine (Circ.H q) = false := rfl

/-- The same for the measured release cell `H ⨾ mz`, which is what every uncomputation in the paper
is built from. -/
theorem straightLine_refuses_release (q : GExpr) :
    straightLine (Circ.seq (Circ.H q) (Circ.mz q)) = false := rfl

#verify_clean straightLine_signed
#verify_clean straightLine_preparesMaskedState
#verify_clean toGate_refuses_H
#verify_clean straightLine_refuses_H
#verify_clean straightLine_refuses_release

end FormalRV.Shor.ProgramAdapters.SignedBasis
