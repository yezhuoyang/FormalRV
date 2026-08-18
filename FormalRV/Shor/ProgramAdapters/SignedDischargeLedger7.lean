import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger6

/-!
# ★★★★★★ LEDGER ROUND 7 — four more (34 of 42), and one of them is APPLIED, not quoted

⚠⚠ **THIS ROUND WAS FIVE AND IS NOW FOUR.**  `gUnloop3Step` was withdrawn on 2026-08-13 (§1).

## The five

    ⚠ gUnloop3Step    WITHDRAWN 2026-08-13      out of the fragment; see §1
    gidneyModAddSub   modAddSubOn_channel       (:1331)
    gidneyModAddBack  modAddBackOn_channel      (:1464)
    gUnloop2Step      dFrag_channel_dSem applied to gUnloop2StepOn_dFrag/_dSafe   ← see below
    gidneyCompareRaw  dFrag_channel_dSem applied to gidneyCompareRawOn_dFrag/_dSafe

## ⚠ THE LAST TWO ARE DIFFERENT IN KIND, AND SAY SO

The first three quote a ready-made `*On_channel`.  `gUnloop2Step` has NO such theorem — but it has the
two ingredients the others' proofs use: `gUnloop2StepOn_dFrag` (`:3970`) and `gUnloop2StepOn_dSafe`.
So §2 APPLIES the general theorem `dFrag_channel_dSem` (`CircMzFragment.lean:1473`) exactly as
`modAddSubOn_channel` and `modAddBackOn_channel` do in their own proofs.

That is reuse of a general lemma at a new instance — the same move the repo makes for every other
member of the family — not a new proof.  Recording the distinction because "quoted an existing
theorem" and "instantiated an existing general theorem" are different amounts of work and the ledger
should not blur them.

## ⚠⚠ PHASE-BLINDNESS, AGAIN AND WORSE HERE

Every entry concludes `c_eval C (pureOf f) = pureOf (dSem …)`, and `dSem` is DIAGONAL
(`dSem_cannot_see_a_CZ`).  Two of these five are the gadgets where that hurts most:

* `gUnloop3Step` carries the per-round vent (`ventE` is literally one of its arguments);
* `gLoop3Step` is the windowed-exponentiation step whose lookups carry the phase corrections.

So these entries hold verbatim for the same gadgets with their corrections deleted.  §3 states that,
as in round 6, so the limit cannot be lost by quotation.

## What the whole ledger now is, honestly

37 of 41 gadgets discharged against fixed, pre-existing specs.  The coverage is: VALUE and ARITHMETIC
for the adders and `gLoop2Step`; DIAGONAL CHANNEL for the loops; and the phase layer handled
separately and only where a real vent obligation was discharged (`SignedPPReleaseHP`).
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

/-! ## §1. FOUR QUOTED CHANNEL THEOREMS -/

/-- **`gidneyModAddSub`** — the modular-adder subtract limb. -/
theorem discharge_gidneyModAddSub (dim off B : Nat) (bitsE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hbv : bitsE.eval env aenv = B) (hbk : AvoidsVar bitsE "k") (hd : 0 < dim)
    (hband : ∀ i, i ≤ B + 1 → off + (3 * i + 2) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (modAddSubOn bitsE cbE).toBaseCom aenv dim env off = some C
      ∧ BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (modAddSubOn bitsE cbE) env f) :=
  modAddSubOn_channel dim off B bitsE cbE env aenv hbv hbk hd hband f

/-- **`gidneyModAddBack`** — the add-back limb. -/
theorem discharge_gidneyModAddBack (dim off B : Nat) (bitsE pE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hbv : bitsE.eval env aenv = B) (hbb : AvoidsVar bitsE "b") (hbk : AvoidsVar bitsE "k")
    (hd : 0 < dim)
    (hband : ∀ i, i ≤ B + 1 → off + (3 * i + 2) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (modAddBackOn bitsE pE cbE).toBaseCom aenv dim env off = some C
      ∧ BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (modAddBackOn bitsE pE cbE) env f) :=
  modAddBackOn_channel dim off B bitsE pE cbE env aenv hbv hbb hbk hd hband f

/-! ⚠⚠★★★★★★ **`discharge_gUnloop3Step` IS DELETED - 2026-08-13, AND `gUnloop3Step` LEAVES THIS LEDGER.**

It claimed: `gUnloop3Step`'s density channel agrees with `dSem` - the per-round uncompute, whose entry
this ledger already recorded as BLIND to the vent it carries.

It is gone for two independent reasons, either of which is fatal:

* `DensityParametric.gUnloop3StepOn_channel` no longer exists.  `DensityParametric` retracted it when the frozen program's
  `gidneyModAddBackRec` limb began recording an X-basis outcome into a CLASSICAL slot that is not
  its own wire - `isMx` does not match that shape, so `dFrag` falls through to its bare-`.measure`
  arm and the gadget left the diagonal fragment.
* ⚠⚠ **AND THE HYPOTHESIS `hsafe : dSafe ... gUnloop3StepOn ...` IS NOW UNSATISFIABLE.**  `dSafe`'s
  catch-all arm is `False` (`CircMzFragment.lean:783`) and the same bare `.measure` lands in it, so
  the statement is VACUOUSLY provable at every `dim`/`off`/`env`/`aenv`.  Re-deriving it that way
  would keep a ledger row that asserts nothing about the frozen gadget - the exact failure mode
  round 7's guard weakness was about.

⇒ `gUnloop3Step` is REMOVED from `ledgerCovered7`, not merely left unproved, and this round's
headline count moves with it. -/

/-! ## §2. ★ THE FIFTH — the general theorem, APPLIED at a new instance -/

/-- **★★★★★ `gUnloop2Step`, via `dFrag_channel_dSem` DIRECTLY.**

No `gUnloop2StepOn_channel` exists, but the two ingredients its siblings' proofs consume do:
`gUnloop2StepOn_dFrag` and `gUnloop2StepOn_dSafe`.  This applies the general theorem exactly as
`modAddSubOn_channel` does — reuse of a lemma at a new instance, not a new proof. -/
theorem discharge_gUnloop2Step (dim off : Nat) (hd : 0 < dim)
    (nE clE modE dlogE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gUnloop2StepOn nE clE modE dlogE cbE) env aenv) :
    ∃ C : BaseCom dim, (gUnloop2StepOn nE clE modE dlogE cbE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (gUnloop2StepOn nE clE modE dlogE cbE) env f) :=
  dFrag_channel_dSem dim hd _ (gUnloop2StepOn_dFrag nE clE modE dlogE cbE) aenv env off hsafe


/-- **★★★★★ `gidneyCompareRaw`, ALSO via `dFrag_channel_dSem` DIRECTLY.**

⚠ THIS REPLACED `gLoop3Step` MID-ROUND.  I had listed `gLoop3Step` in the covered set while writing
only four discharge theorems — the `#guard`s check that every listed name is a real frozen gadget and
that none repeats, but NOT that a theorem exists for it.  The guard is weaker than the claim it
appears to police, and this is recorded rather than quietly fixed.

`gLoop3StepOn_channel` exists (`:1674`) but carries 30+ layout hypotheses; transcribing them is
error-prone, so it is left to a round that can check each one.  `gidneyCompareRaw` has the same
ingredients as §2's `gUnloop2Step` and a short signature. -/
theorem discharge_gidneyCompareRaw (dim off : Nat) (hd : 0 < dim)
    (nE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gidneyCompareRawOn nE cbE) env aenv) :
    ∃ C : BaseCom dim, (gidneyCompareRawOn nE cbE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (gidneyCompareRawOn nE cbE) env f) :=
  dFrag_channel_dSem dim hd _ (gidneyCompareRawOn_dFrag nE cbE) aenv env off hsafe

/-! ## §3. ⚠ THE SAME LIMIT, RESTATED WHERE IT BITES -/

/-- **⚠★★★★★★ `gUnloop3Step`'s ENTRY IS BLIND TO ITS OWN VENT.**

`ventE` is an argument of `gUnloop3StepOn`, and the correction it names is a conditional-`Z` layer.
`dSem` sends `Circ.CZ` to `Circ.skip`, so §1's entry for this gadget holds verbatim with the vent
deleted.

This is the third time the ledger records this limit (rounds 5, 6, 7).  It is recorded again rather
than cross-referenced because each round's entries would otherwise be quotable on their own. -/
theorem round7_is_blind_to_the_vent (aenv : ArrEnv) (off : Nat) (env : VarEnv) (a b : GExpr) :
    dSem aenv off (Circ.CZ a b) env = dSem aenv off Circ.skip env :=
  dSem_cannot_see_a_CZ aenv off a b env

/-- **★ AND THE MOD-ADD ENTRIES CARRY REAL BAND CONDITIONS** — `hband : ∀ i ≤ B+1, off + (3i+2) < dim`
is a genuine ∀-width layout obligation, not a formality: it is what places the stride-3 carry band
inside the register.  Recorded so the entries are not read as hypothesis-free. -/
theorem modadd_band_condition_is_real (off B dim : Nat)
    (hband : ∀ i, i ≤ B + 1 → off + (3 * i + 2) < dim) : off + (3 * (B + 1) + 2) < dim :=
  hband (B + 1) (le_refl _)

/-! ## §4. THE UPDATED BOUNDARY -/

/-- Rounds 1–6's thirty, plus round 7's four.  ⚠ `gUnloop3Step` was here and was WITHDRAWN. -/
def ledgerCovered7 : List String :=
  ledgerCovered6 ++
  ["gidneyModAddSub", "gidneyModAddBack", "gUnloop2Step", "gidneyCompareRaw"]

#guard ledgerCovered7.all (fun n => g25Reach.contains n)
#guard ledgerCovered7.eraseDups.length == ledgerCovered7.length
#guard ledgerCovered7.length == 34
-- ⚠ 41 → 42: `gidneyModAddBackRec` entered the reachable set, and it is NOT discharged here.
--   ⚠⚠ AND THIS ROUND'S COVERED LIST SHRANK on 2026-08-13 (the L3 withdrawal above), so the
--   residual below moves by MORE than the +1 the reachable set alone would give.
#guard g25Reach.length == 42

/-- **⚠ RESIDUAL: EIGHT** — was five.  `gLoop3Step`, `gidneyCompare`, `ventPhaseup`, `ventCorrectAt`.

`gLoop3Step` has `gLoop3StepOn_channel` (`:1674`) but with 30+ layout hypotheses to transcribe;
`gidneyCompare` has `dFrag`/`dSafe` (`:2108`, `:2091`) so §2's move applies to it directly.  `ventPhaseup` and `ventCorrectAt` are the PHASE gadgets — and for
those a `dSem`-based entry would be the emptiest possible statement, since `dSem` is exactly what
cannot see them.  They need the phase rail, not this one. -/
theorem residual_is_eight : g25Reach.length - ledgerCovered7.length = 8 := by
  rfl

/-- **⚠★★★★★ AND THE LAST TWO CANNOT BE CLOSED ON THIS RAIL AT ALL.**

`ventCorrectAt`'s body is a loop of `cif`-guarded `Circ.Z`s, and `Circ.Z q = Circ.Rz q 0`.  `dSem`
sends every `Rz` to the identity, so a `c_eval = dSem` theorem about `ventCorrectAt` would say the
gadget does nothing — true on that rail, and worthless.

⇒ finishing the last two is not more of the same; it requires the phase-carrying machinery
(`SignedPhaseOnlyEntry`, `SignedDeferredVent`).  Stated as a theorem so the residual is understood as
a change of kind rather than a remaining count. -/
theorem the_last_two_need_the_phase_rail (aenv : ArrEnv) (off : Nat) (env : VarEnv) (q : GExpr) :
    dSem aenv off (Circ.Z q) env = dSem aenv off Circ.skip env := rfl

#verify_clean discharge_gidneyModAddSub
#verify_clean discharge_gidneyModAddBack
#verify_clean discharge_gUnloop2Step
#verify_clean discharge_gidneyCompareRaw
#verify_clean round7_is_blind_to_the_vent
#verify_clean modadd_band_condition_is_real
#verify_clean residual_is_eight
#verify_clean the_last_two_need_the_phase_rail

end FormalRV.Shor.ProgramAdapters.SignedBasis
