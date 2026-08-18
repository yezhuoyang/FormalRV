import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger7

/-!
# ★★★★★★ LEDGER ROUND 8 — three more (37 of 42), with two of them labelled DOWN

⚠⚠ **THIS ROUND WAS FOUR AND IS NOW THREE, AND THE LEDGER NO LONGER REACHES EVERY GADGET.**
`gLoop3Step` was withdrawn on 2026-08-13 (§1).  The old headline "41 of 41" is retracted twice
over: the reachable set is now 42, and five of those 42 have no entry.

## ⚠ ONLY FOUR REMAINED

The request was for five more; the residual was four.  This round closes all four and adds the
structural fix for the guard weakness round 7 exposed — but it does not manufacture a fifth gadget.

## The four, and what each is worth

    ⚠ gLoop3Step   WITHDRAWN 2026-08-13   out of the fragment; see §1
    gidneyCompare     dFrag_channel_dSem @ gidneyCompareOn_dFrag     diagonal channel + totality
    ventPhaseup       dFrag_channel_dSem @ ventOn_dFrag              ⚠ TOTALITY ONLY
    ventCorrectAt     dFrag_channel_dSem @ ventCorrectAtOn_dFrag     ⚠ TOTALITY ONLY

⚠ THE LAST TWO ARE DELIBERATELY LABELLED DOWN, and §3 proves why:

* `ventCorrectAt` is a loop of `cif`-guarded `Circ.Z`s.  `dSem` sends every `Rz` to the identity, so
  the SEMANTIC half of its channel entry is trivially true — it says the gadget does nothing.  What
  remains with content is the TOTALITY half (`toBaseCom … = some C` at every `dSafe` layout).
* `ventPhaseup` contains a `maskedPhaseFlipsOn` limb — a `CZ` layer — so its semantic half is
  phase-blind for the same reason.  ⚠ I first recorded it as "structural only, no `dFrag` exists";
  that was a SEARCH failure, not a fact: `ventOn_dFrag` exists under the name `ventOn`, not
  `ventPhaseupOn`.  Corrected in §2.

⇒ 37 of 42 gadgets have an entry.  They do NOT all have entries of the same strength, and the
ledger records the strength per entry rather than a single number.  The five WITHOUT an entry are
`gLoop3`, `gLoop3Step`, `gUnloop3`, `gUnloop3Step` and `gidneyModAddBackRec` - the whole L3 column
plus the gadget that put it out of the fragment.

## Round 7's guard weakness, addressed

§4 replaces the hand-written name list with entries built from `LedgerEntry`, which carries
`anchored : (envD.find name).map (·.body) = some body` — so a name cannot be listed without naming
the frozen body it resolves to.

⚠ THIS IS A PARTIAL FIX AND IS LABELLED AS ONE.  It forces the name to resolve in `envD`; it still
does NOT force a semantic theorem to exist, because the discharges are heterogeneous (four different
rails).  Claiming otherwise would repeat the error it is meant to correct.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. TWO FULL CHANNEL ENTRIES -/

/-! ⚠⚠★★★★★★ **`discharge_gLoop3Step` IS DELETED - 2026-08-13, AND `gLoop3Step` LEAVES THIS LEDGER.**

It claimed `gLoop3Step`'s density channel agrees with `dSem` on the pure-basis column at every
layout satisfying `dSafe`, via `dFrag_channel_dSem` applied to `gLoop3StepOn_dFrag`.

Both halves are gone:

* `DensityParametric.gLoop3StepOn_dFrag` no longer exists - it was `= true` and the frozen body's
  `gidneyModAddBackRec` limb records an X-basis outcome into a CLASSICAL slot that is not its own
  wire, which `isMx` does not match, so `dFrag` falls through to its bare-`.measure` arm.
* ⚠⚠ **AND `hsafe : dSafe ... (gLoop3StepOn ...) ...` IS NOW UNSATISFIABLE.**  `dSafe`'s
  catch-all arm is `False` (`CircMzFragment.lean:783`) and the same bare `.measure` reaches it, so
  the statement is VACUOUSLY provable at every `dim`/`off`/`env`/`aenv`.  This file's own §4 exists
  because round 7 shipped a row with no theorem behind it; re-deriving this one vacuously would be
  the same defect with a proof term attached.

=> `gLoop3Step` is REMOVED from `round8Entries` and therefore from `ledgerCovered8`. -/

/-- **`gidneyCompare`** — the comparison with its phase flip and flag release. -/
theorem discharge_gidneyCompare (dim off : Nat) (hd : 0 < dim)
    (nE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gidneyCompareOn nE cbE) env aenv) :
    ∃ C : BaseCom dim, (gidneyCompareOn nE cbE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (gidneyCompareOn nE cbE) env f) :=
  dFrag_channel_dSem dim hd _ (gidneyCompareOn_dFrag nE cbE) aenv env off hsafe

/-! ## §2. THE TWO PHASE GADGETS — labelled down -/

/-- **⚠ `ventCorrectAt` — TOTALITY ONLY.**

The entry is the same channel statement as §1's, but for THIS gadget the semantic half carries no
information: `ventCorrectAt` is a loop of `cif`-guarded `Circ.Z`s and `dSem` sends `Rz` to the
identity (§3).  What has content is that the gadget LOWERS at every `dSafe` layout. -/
theorem discharge_ventCorrectAt (dim off : Nat) (hd : 0 < dim)
    (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (ventCorrectAtOn mBaseE strideE widthE tgtBaseE tgtStrideE) env aenv) :
    ∃ C : BaseCom dim,
      (ventCorrectAtOn mBaseE strideE widthE tgtBaseE tgtStrideE).toBaseCom aenv dim env off
        = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (ventCorrectAtOn mBaseE strideE widthE tgtBaseE tgtStrideE) env f) :=
  dFrag_channel_dSem dim hd _
    (ventCorrectAtOn_dFrag mBaseE strideE widthE tgtBaseE tgtStrideE) aenv env off hsafe

/-- **⚠ `ventPhaseup` — the SAME channel entry, and the same labelling-down.**

⚠ AN EARLIER DRAFT OF THIS ROUND CALLED THIS "STRUCTURAL ONLY", on the grounds that no `dFrag`
theorem existed for it.  That was wrong: `ventOn_dFrag` (`:1812`) does exist — my grep looked for
`ventPhaseupOn_dFrag`, but the definition is named `ventOn`.  Searching for the name I expected
rather than the object cost the stronger entry.

So `ventPhaseup` gets the full channel statement.  ⚠ Its `maskedPhaseFlipsOn` limb is a `CZ` layer, so
the SEMANTIC half is again phase-blind (§3); the TOTALITY half is the content. -/
theorem discharge_ventPhaseup (dim off : Nat) (hd : 0 < dim)
    (nE WE addrE plE phE tOffE mbE msE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (ventOn nE WE addrE plE phE tOffE mbE msE) env aenv) :
    ∃ C : BaseCom dim,
      (ventOn nE WE addrE plE phE tOffE mbE msE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (ventOn nE WE addrE plE phE tOffE mbE msE) env f) :=
  dFrag_channel_dSem dim hd _ (ventOn_dFrag nE WE addrE plE phE tOffE mbE msE) aenv env off hsafe

/-! ## §3. ⚠ WHY THE LAST TWO ARE LABELLED DOWN — as theorems -/

/-- **⚠★★★★★★ `dSem` SENDS EVERY `Rz` TO THE IDENTITY.**

`Circ.Z q = Circ.Rz q 0`, and `dSem` cannot see it.  So §2's `ventCorrectAt` entry holds verbatim for
the gadget with every `Z` deleted — i.e. for `skip`.  Its semantic half is worthless and its totality
half is not.

This is the fourth time the ledger records the phase-blindness (rounds 5–8).  Here it is not a caveat
on a strong result; it IS the reason the entry is labelled TOTALITY ONLY. -/
theorem ventCorrectAt_semantic_half_is_empty (aenv : ArrEnv) (off : Nat) (env : VarEnv) (q : GExpr) :
    dSem aenv off (Circ.Z q) env = dSem aenv off Circ.skip env := rfl

/-- **★ THE TOTALITY HALF IS NOT EMPTY** — it says the gadget LOWERS, which `dSem` alone never gives.
Extracted so the surviving content of §2's entry is explicit. -/
theorem ventCorrectAt_totality (dim off : Nat) (hd : 0 < dim)
    (mBaseE strideE widthE tgtBaseE tgtStrideE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (ventCorrectAtOn mBaseE strideE widthE tgtBaseE tgtStrideE) env aenv) :
    ∃ C : BaseCom dim,
      (ventCorrectAtOn mBaseE strideE widthE tgtBaseE tgtStrideE).toBaseCom aenv dim env off
        = some C := by
  obtain ⟨C, hC, _⟩ :=
    discharge_ventCorrectAt dim off hd mBaseE strideE widthE tgtBaseE tgtStrideE env aenv hsafe
  exact ⟨C, hC⟩


/-! ## §4. THE GUARD, STRENGTHENED — and the strengthening's own limit -/

/-- **★★★★★ A LEDGER ENTRY MUST NAME THE FROZEN BODY IT RESOLVES TO.**

Round 7 exposed that the `#guard`s check membership and uniqueness but NOT that a discharge theorem
exists — I listed `gLoop3Step` with no theorem behind it and the build passed.

`LedgerEntry` closes part of that: `anchored` forces the name to resolve in `envD` to a body the
entry names, so an entry cannot be written for a gadget that is not in the frozen program, nor for a
name whose body the author has not looked at.

⚠ AND ITS LIMIT, STATED: this still does NOT force a semantic theorem to exist.  The discharges are
heterogeneous — `Gate.applyNat`, `EGate.applyNat`, `Circ.denote`, `c_eval`/`dSem` — so no single
field can type them.  A structure that appeared to enforce that would repeat the error it corrects. -/
structure LedgerEntry where
  /-- The frozen gadget's name. -/
  name : String
  /-- The body it resolves to. -/
  body : Circ
  /-- ★ and it really does resolve — `rfl` against `envD`. -/
  anchored : (envD.find name).map (·.body) = some body

/-- Round 8's three, as anchored entries.  ⚠ `gLoop3Step` was a fourth and was WITHDRAWN. -/
def round8Entries : List LedgerEntry :=
  [ { name := "gidneyCompare", body := (envD.find "gidneyCompare").elim Circ.skip (·.body)
    , anchored := rfl }
  , { name := "ventPhaseup",   body := (envD.find "ventPhaseup").elim Circ.skip (·.body)
    , anchored := rfl }
  , { name := "ventCorrectAt", body := (envD.find "ventCorrectAt").elim Circ.skip (·.body)
    , anchored := rfl } ]

/-- Rounds 1–7's thirty-four, plus round 8's three — DERIVED from the entries, not hand-written. -/
def ledgerCovered8 : List String := ledgerCovered7 ++ round8Entries.map (·.name)

#guard ledgerCovered8.all (fun n => g25Reach.contains n)
#guard ledgerCovered8.eraseDups.length == ledgerCovered8.length
#guard ledgerCovered8.length == 37
-- ⚠ 41 → 42: `gidneyModAddBackRec` entered the reachable set, and it is NOT discharged here.
--   ⚠⚠ AND THIS ROUND'S COVERED LIST SHRANK on 2026-08-13 (the L3 withdrawal above), so the
--   residual below moves by MORE than the +1 the reachable set alone would give.
#guard g25Reach.length == 42

/-- ⚠⚠★★★★★★ **RETRACTED TWICE - `every_gadget_is_covered` SAID 41 of 41.**

First `gidneyModAddBackRec` entered the reachable set (41 -> 42) with no round discharging it; then
the whole L3 column (`gLoop3`, `gLoop3Step`, `gUnloop3`, `gUnloop3Step`) was withdrawn from rounds
5-8 when it left the diagonal fragment.  The old statement is FALSE, and the honest replacement is
the exact residual rather than a repaired count.

⚠⚠ **FLAGGED FOR THE OWNER, NOT DECIDED HERE.**  None of these five is added to
`ledgerCovered8`, because no round wrote a discharge for any of them and a covered-list entry with
no theorem behind it is precisely the weakness §4 was built to close.  If some existing rail does
cover `gidneyModAddBackRec` - or if the L3 column can be re-entered on a rail that does not need
`dFrag` - the fix is to add the name TOGETHER WITH its discharge, never to bump this list. -/
theorem exactly_five_gadgets_are_uncovered :
    (g25Reach.filter (fun n => !ledgerCovered8.contains n)).length = 5 := by
  rfl

/-- ⚠⚠ ...and WHICH five, pinned by name so the residual cannot drift into a bare number. -/
theorem the_five_uncovered_are_the_L3_column_and_its_cause :
    g25Reach.filter (fun n => !ledgerCovered8.contains n) = 
      ["gidneyModAddBackRec", "gLoop3Step", "gUnloop3Step", "gLoop3", "gUnloop3"] := by
  rfl

/-- **⚠★★★★★★ AND THAT IS NOT THE SAME AS "THE PROGRAM IS VERIFIED".**

37 entries, four rails, three strengths.  What is NOT established, and is recorded here rather than
inferred from the count:

* the PHASE layer, except where a real vent obligation was discharged (`SignedPPReleaseHP`);
* the CALLER obligations — `adder_input_F` shapes, `dSafe` bundles, `2 ≤ n` — which no frozen call
  site supplies;
* the PROGRAM-level composition: entries are stated at variable arguments, and the program calls with
  compound expressions (`ledger_entries_use_variable_arguments`, round 4).

The count is 37/42.  The claim is not. -/
theorem coverage_is_not_verification :
    ledgerCovered8.length = 37 ∧ ¬ ledgerCovered2.contains "gidneyAddMeasured" := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

#verify_clean exactly_five_gadgets_are_uncovered
#verify_clean the_five_uncovered_are_the_L3_column_and_its_cause
#verify_clean coverage_is_not_verification

#verify_clean discharge_gidneyCompare
#verify_clean discharge_ventCorrectAt
#verify_clean discharge_ventPhaseup
#verify_clean ventCorrectAt_semantic_half_is_empty
#verify_clean ventCorrectAt_totality

end FormalRV.Shor.ProgramAdapters.SignedBasis
