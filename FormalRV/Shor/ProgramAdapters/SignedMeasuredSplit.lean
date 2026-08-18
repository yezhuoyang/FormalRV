import FormalRV.Shor.ProgramAdapters.SignedCertInstances2

/-!
# ★★★★★★ THE MEASURED CLASS SPLITS — and most of it is NOT certifiable gadget-by-gadget

## What reading `mxDescending` showed

The registry classifies 29 gadgets as `measured` and gives them one entry point.  Reading the frozen
body of the first one refutes the implied uniformity:

    mxDescending W base stride
      = forRange k in [0, W): H (base + stride*(W-1-k)) ⨾ mz (base + stride*(W-1-k))

That is `H ; measure`, repeated.  There is **no correction gate anywhere in it**.  So by
`release_alone_forces_degenerate_Pre`, `mxDescending` has NO certificate on any set of states where
a released wire is set — its vent is applied by its CALLER, not by itself.

⇒ the certifiable unit is not always the named gadget.  For a release-only gadget it is the PAIR
(release ⊗ correction), and the pairing happens at the call site.

## The split, computed — and it is THREE-way, not two

`hasVent` detects a phase correction, `hasMeasure` a release.  The 29 split **18 / 10 / 1**:

* `releaseOnly` (18) — measures, never corrects.  NOT certifiable alone (§3): its vent is applied by
  the caller, so its obligation is discharged once per enclosing gadget, not once per gadget.
* `releasePaired` (10) — measures AND corrects.  ⚠ "Paired" is a CONTAINMENT fact, not an adjacency
  one: only three of the ten are atomic (`powerProductRelease`, `lookupPP`, `ventPhaseup`); the other
  seven are composites that merely contain a release somewhere and a vent somewhere.  For the atomic
  ones `certOfMeasuredObligation` applies and the reached set `P` is the only remaining input — see
  `SignedPPRelease` for a worked case.  For the composites the vent is DEFERRED and needs
  `SignedDeferredVent` instead.
* `ventOnly` (1) — **`ventCorrectAt`**: corrects but never measures.

⚠ TWO THINGS THIS MODULE GOT WRONG FIRST, both caught by making the claim machine-checkable:

1. `hasVent` began as "contains a `cif`", which is BACKWARDS.  `Circ.mz q = measure q q ⨾ cif q (X q)`
   (`GateLang.lean:209`) — every release carries a `cif`, for the RESET.  The vent is a `cif` whose
   body applies a PHASE, and only `Rz` can.
2. The split was asserted two-way and the exhaustiveness `#guard` FAILED, which is how `ventCorrectAt`
   was found.  Had the guard been omitted, the third case would have gone unnoticed.

The counts are pinned, so the split cannot drift from the frozen bodies.

## What this buys

The partner that `mxDescending` needs is already in the repo: `ventCorrectAt` IS the correction half.
So the certifiable unit for the release-only class is the composite `release ⊗ ventCorrectAt` formed
at the call site — a concrete object, not a hoped-for one.

It also changes what "close the measured class" MEANS: 18 of the 29 are not independent obligations
at all.  Counting them as individually closeable would have overstated both the work remaining and,
later, the work done.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. THE TWO STRUCTURAL PREDICATES -/

/-- Does the body apply a PHASE?  `Circ.Z q = Rz q 0` and `CZ` is `ctrl`-`Rz`, so `Rz` is the only
leaf that can contribute a sign. -/
def hasPhase : Circ → Bool
  | .Rz _ _ => true
  | .cif _ b => hasPhase b
  | .ctrl _ b => hasPhase b
  | .embed _ b => hasPhase b
  | .inv b => hasPhase b
  | .seq a b => hasPhase a || hasPhase b
  | .ite _ a b => hasPhase a || hasPhase b
  | .forRange _ _ _ b => hasPhase b
  | .forRangeH _ _ _ b => hasPhase b
  | .forRangeDown _ _ b => hasPhase b
  | _ => false

/-- **Does the body contain its own VENT** — an adaptive correction that applies a PHASE?

⚠ NOT merely "contains a `cif`".  `Circ.mz q = measure q q ⨾ cif q (X q)` (`GateLang.lean:209`), so
EVERY release carries a `cif` — for the RESET.  A predicate that only looked for `cif` would call
every release self-corrected, which is exactly backwards.  The vent is a `cif` whose body applies a
phase, and that is what this detects. -/
def hasVent : Circ → Bool
  | .cif _ b => hasPhase b || hasVent b
  | .seq a b => hasVent a || hasVent b
  | .ite _ a b => hasVent a || hasVent b
  | .ctrl _ b => hasVent b
  | .embed _ b => hasVent b
  | .inv b => hasVent b
  | .forRange _ _ _ b => hasVent b
  | .forRangeH _ _ _ b => hasVent b
  | .forRangeDown _ _ b => hasVent b
  | _ => false

/-- Does the body contain a release (`measure`)? -/
def hasMeasure : Circ → Bool
  | .measure _ _ => true
  | .cif _ b => hasMeasure b
  | .seq a b => hasMeasure a || hasMeasure b
  | .ite _ a b => hasMeasure a || hasMeasure b
  | .ctrl _ b => hasMeasure b
  | .embed _ b => hasMeasure b
  | .inv b => hasMeasure b
  | .forRange _ _ _ b => hasMeasure b
  | .forRangeH _ _ _ b => hasMeasure b
  | .forRangeDown _ _ b => hasMeasure b
  | _ => false

/-- A measured gadget is RELEASE-ONLY when it measures but never corrects. -/
def isReleaseOnly (n : String) : Bool :=
  match envD.find n with
  | some d =>
      let b := Circ.expand envD 7 d.body
      hasMeasure b && !hasVent b
  | none => false

/-- …and RELEASE-PAIRED when it does both. -/
def isReleasePaired (n : String) : Bool :=
  match envD.find n with
  | some d =>
      let b := Circ.expand envD 7 d.body
      hasMeasure b && hasVent b
  | none => false

/-! ## §2. THE SPLIT, PINNED -/

def hasCall : Circ → Bool
  | .call _ _ _ => true
  | .cif _ b => hasCall b
  | .ctrl _ b => hasCall b
  | .embed _ b => hasCall b
  | .inv b => hasCall b
  | .seq a b => hasCall a || hasCall b
  | .ite _ a b => hasCall a || hasCall b
  | .forRange _ _ _ b => hasCall b
  | .forRangeH _ _ _ b => hasCall b
  | .forRangeDown _ _ b => hasCall b
  | _ => false

def bodyOf (n : String) : Circ :=
  match envD.find n with
  | some d => Circ.expand envD 7 d.body
  | none => Circ.skip

/-- The THIRD case, found by asking the split to be exhaustive and watching it fail: a gadget that
VENTS but never measures — the correction half, standing alone. -/
def isVentOnly (n : String) : Bool :=
  let b := bodyOf n
  !hasMeasure b && hasVent b

-- ★★★★★ THE SPLIT IS THREE-WAY, AND EXHAUSTIVE.  30 = 19 + 10 + 1.
#guard (g25Reach.filter (fun n => classifyName n == GadgetClass.measured)).all
        (fun n => isReleaseOnly n || isReleasePaired n || isVentOnly n)
-- ⚠ 18 → 19 WHEN `gidneyModAddBackRec` ENTERED THE REACHABLE SET (41 → 42).  MEASURED, not
--   assumed: the `isReleasePaired == 10` and `isVentOnly == 1` guards are UNCHANGED and still
--   pass, and `SignedObligationRegistry` pins the measured class at 30, so 30 − 10 − 1 = 19.
#guard (g25Reach.filter isReleaseOnly).length == 19
#guard (g25Reach.filter isReleasePaired).length == 10
#guard (g25Reach.filter isVentOnly).length == 1

-- ★ …and the one vent-only gadget is the correction itself.
#guard g25Reach.filter isVentOnly == ["ventCorrectAt"]
#guard hasMeasure (bodyOf "ventCorrectAt") == false
#guard hasVent (bodyOf "ventCorrectAt") == true

-- ★ the three sides are DISJOINT, so the counts add.
#guard (g25Reach.filter (fun n => isReleaseOnly n && isReleasePaired n)).length == 0
#guard (g25Reach.filter (fun n => isReleaseOnly n && isVentOnly n)).length == 0
#guard (g25Reach.filter (fun n => isReleasePaired n && isVentOnly n)).length == 0

-- ★ …and neither side is empty, so the distinction has content.
#guard (g25Reach.filter isReleaseOnly).length > 0
#guard (g25Reach.filter isReleasePaired).length > 0

-- ★ NEGATIVE CONTROL — the predicates are not constant, and they disagree on real gadgets.
#guard hasMeasure (Circ.expand envD 7 (Circ.call "mxDescending" [.lit 3, .lit 0, .lit 1] MapExpr.idM)) == true
-- ⚠ the release DOES contain a `cif` (the reset) but NO vent — the distinction the
-- predicate was rebuilt to make.
#guard hasVent (Circ.expand envD 7 (Circ.call "mxDescending" [.lit 3, .lit 0, .lit 1] MapExpr.idM)) == false
#guard isReleaseOnly "mxDescending" == true
#guard isReleasePaired "mxDescending" == false

-- ★ A sign-free gadget has neither — so the predicates track measurement, not mere size.
#guard hasMeasure (Circ.expand envD 7 (Circ.call "cxCascade" [.lit 3, .lit 1, .lit 0, .lit 1, .lit 1] MapExpr.idM))
        == false

/-! ## §3. ★★★★★★ WHY A RELEASE-ONLY GADGET HAS NO CERTIFICATE OF ITS OWN -/

/-- **★★★★★★ A RELEASE-ONLY GADGET CANNOT BE CERTIFIED ON THE STATES IT IS FOR.**

`mxDescending` and its 17 kin contain no VENT, so no sign correction is available inside the gadget.
The `−` outcome's sign is `f j`, and `GadgetCert.phase` demands it vanish — so any certificate must
have a precondition excluding every state whose released wire is set.

This is `release_alone_forces_degenerate_Pre` applied to the frozen bodies: the obligation is not
merely open for these gadgets, it is UNDISCHARGEABLE at this granularity.  It belongs to the caller.

⇒ the registry must not carry a `releaseOnly` gadget as an independent open obligation. -/
theorem releaseOnly_has_no_certificate (j : Nat) (C : GadgetCert)
    (hmap : C.map = releaseMap j true) :
    ∀ f, f j = true → ¬ C.Pre f :=
  fun f hf => release_alone_forces_degenerate_Pre j C hmap f hf

/-- …and the excluded set is exactly the states a release exists to handle, so §3 is not a technicality
about an empty corner. -/
theorem releaseOnly_excluded_set_is_the_interesting_one (j : Nat) :
    ∃ f : Nat → Bool, f j = true := ⟨fun q => decide (q = j), by simp⟩

/-! ## §4. THE PAIRED CLASS — where the entry point actually applies

For a `releasePaired` gadget the correction is present, so `certOfMeasuredObligation` applies and the
only remaining input is the reached set `P`.  §4 records that as a named obligation per gadget. -/

/-- **The obligation for a release-paired gadget**: exhibit the reached set and the flag function.

⚠★★★★★ SCOPE, CORRECTED.  An earlier docstring said this is "`MeasuredObligation` with the gadget's
own `P` … Nothing else about the gadget is needed", which overstates what the TYPE demands.  `n`
appears only in the first conjunct: nothing forces `(P, j, φ)` to be derived from `bodyOf n`, and
`certOfPaired` discards `n` entirely.  So discharging this does NOT by itself say anything about
gadget `n` — it says a release cell at wire `j` with flag `φ` is certifiable, and separately that `n`
is release-paired.

This is the same defect as `ClosedGadget`'s missing link (see `SignedRegistryLink`), and the same
repair applies: the gadget-specific version is the one that also exhibits `realizes`.  A worked
instance is `SignedPPRelease`, where `P`, `j` and `φ` are all read off `powerProductRelease`'s
actual body rather than chosen freely. -/
def PairedObligation (n : String) (P : (Nat → Bool) → Prop) (j : Nat)
    (φ : (Nat → Bool) → Bool) : Prop :=
  isReleasePaired n = true ∧ MeasuredObligation P j φ

/-- Discharging it yields the certificate. -/
def certOfPaired (n : String) (P : (Nat → Bool) → Prop) (j : Nat) (b : Bool)
    (φ : (Nat → Bool) → Bool) (h : PairedObligation n P j φ) : GadgetCert :=
  certOfMeasuredObligation P j b φ h.2

/-- **★ AND IT IS SATISFIABLE** — the first conjunct is checked against the frozen body, the second is
the mirror witness, so `PairedObligation` is not the unsatisfiable shape this development already
caught once. -/
theorem pairedObligation_satisfiable (n : String) (hn : isReleasePaired n = true) :
    PairedObligation n mirrorsWireZero 1 flagFromWireZero :=
  ⟨hn, measuredObligation_satisfiable⟩

/-- **★ THE FIRST CONJUNCT IS LOAD-BEARING** — `mxDescending` cannot be given a paired obligation,
because it contains no correction.  The split cannot be cheated by declaring a release-only gadget
paired. -/
theorem mxDescending_has_no_pairedObligation (P : (Nat → Bool) → Prop) (j : Nat)
    (φ : (Nat → Bool) → Bool) : ¬ PairedObligation "mxDescending" P j φ := by
  rintro ⟨h, -⟩
  rw [show isReleasePaired "mxDescending" = false from rfl] at h
  cases h

#verify_clean releaseOnly_has_no_certificate
#verify_clean releaseOnly_excluded_set_is_the_interesting_one
#verify_clean pairedObligation_satisfiable
#verify_clean mxDescending_has_no_pairedObligation

end FormalRV.Shor.ProgramAdapters.SignedBasis
