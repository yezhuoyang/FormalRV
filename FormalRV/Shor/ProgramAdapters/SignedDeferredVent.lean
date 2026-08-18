import FormalRV.Shor.ProgramAdapters.SignedMeasuredSplit

/-!
# ★★★★★★ SOME VENTS ARE DEFERRED — and the per-cell model cannot express those

⚠ AN EARLIER DRAFT OF THIS HEADER SAID "the per-cell model does not match the frozen program".  That
is FALSE and is corrected here.  The program contains BOTH shapes, and reading only one call site is
what produced the overclaim:

* **ADJACENT** — `powerProductRelease` (`GE2021/Unlookup/Bodies.lean:50-57`) is
  `H m ⨾ measure m ⨾ cif m (CZ (ppBase+S) (addrBase+i) ⨾ X m)`.  The vent fires immediately, and the
  `CZ` lands on two wires OTHER than the released one — so `releaseVentCert_of_flag` is exactly right
  here, with `φ f = f (ppBase+S) && f (addrBase+i)`.  See `SignedPPRelease.lean`, where this closes.
* **DEFERRED** — `ventCorrectAt` (below) fires a whole circuit later.  That is what this module is for.

Both models are load-bearing; neither subsumes the other.

## What the deferred call site says

`SignedCertInstances.releaseVentCert` composes the release DIRECTLY with its correction:

    (releaseMap j b).comp ⟨τ, id⟩

i.e. it assumes the vent fires immediately after the release, with nothing in between.  The frozen
program does not do that.  At `Gidney2025Direct.lean:1111` the only `ventCorrectAt` call is

    gc "ventCorrectAt" [helpBase+1, 3, ell+1, helpBase+1, 3]

with body (`Gidney2025Vocab.lean:293-295`)

    forRange b in [0, width):  cif (mBase + stride*b) (Z (tgtBase + tgtStride*b))

so `mBase = tgtBase` and `stride = tgtStride`: **the classical mask slot and the target wire carry the
same index**.  The `Z` lands on the very wire that was measured out — and the release RESET that wire.
The correction is not paying a debt on a wire that still holds the value; it fires, in the source's
own words, "exactly where unloop3's helper AGAIN HOLDS `P_{j-1}` — the value that was measured".

⇒ an entire sign-free circuit (`unloop3`) runs between the release and its vent, and the cancellation
depends on that circuit RESTORING the measured value.  A per-cell certificate cannot express this,
and `SignedVentClosure`'s header already conceded the point in prose — "the paper's `venting_into`
table … is a coarser mechanism than the single-cell vent treated here".  This module builds it.

⚠ AND THE `releasePaired` LABEL IS COARSER THAN IT LOOKS.  Of the 10 gadgets
`SignedMeasuredSplit.isReleasePaired` accepts, only three are atomic (`powerProductRelease`,
`lookupPP`, `ventPhaseup`); the other seven — `gLoop1`, `gLoop3Step`, `gLoop4Step`, `gUnloop3Step`,
`gLoop3`, `gLoop4`, `gUnloop3` — are COMPOSITES that merely contain a release somewhere and a vent
somewhere.  For those, "paired" carries no adjacency claim at all, and `PairedObligation`'s promise
that `certOfMeasuredObligation` "applies directly" holds only for the atomic three.

## The algebra

Write `o` for the outcome bit, `m` for the released wire, `tgt` for the wire the `Z` lands on, and `U`
for the interval.  Three signs are in play:

    release :  o && f m                        -- X-basis kickback, on the PRE-release value
    interval:  U.sg (update f m false)         -- must be sign-free
    vent    :  o && (U.pm (update f m false)) tgt

and the total is `xor (xor (o && f m) (U.sg …)) (o && (U.pm …) tgt)`.  It vanishes iff the interval is
sign-free AND

    (U.pm (update f m false)) tgt = f m                                            (★)

**(★) is the whole obligation**: *the interval restores the measured value onto the target wire.*  That
is precisely the sentence the paper uses to justify the correction, now stated as an equation over the
value rail — a rail this repo has.

## What it costs

The obligation is strictly HARDER than the per-cell one: `hrestore` quantifies over the interval, so
discharging it for `unloop3` means knowing `unloop3`'s value action.  Stating it honestly is the point.
§4's witness shows why nothing weaker will do: with `U = identity` the equation forces `f m = false`,
i.e. it degenerates to exactly the vacuous case `release_alone_forces_degenerate_Pre` describes.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. THE DEFERRED-VENT OBLIGATION -/

/-- **★★★★★★ A RELEASE AND ITS DEFERRED VENT, WITH THE INTERVAL EXPLICIT.**

`U` is the circuit between them.  The two conditions are exactly what the algebra needs, and nothing
more: the interval contributes no sign, and it restores the measured value onto the target wire. -/
structure DeferredVent where
  /-- The released wire.  Its X-basis outcome is recorded in the classical slot of the same index. -/
  m : Nat
  /-- The wire the compensating `Z` lands on.  ⚠ MAY EQUAL `m` — it does in the frozen program. -/
  tgt : Nat
  /-- The measurement outcome this branch is conditioned on. -/
  o : Bool
  /-- The interval: everything the program does between the release and the vent. -/
  U : SMap
  /-- The states reached at the release. -/
  P : (Nat → Bool) → Prop
  /-- The interval is sign-free on the post-release states. -/
  hU : ∀ f, P f → U.sg (update f m false) = false
  /-- ★ (★) THE VENT EQUATION: the interval restores the measured value onto the target wire. -/
  hrestore : ∀ f, P f → (U.pm (update f m false)) tgt = f m

/-- The composite map: release, then the interval, then the conditional `Z`. -/
def DeferredVent.map (D : DeferredVent) : SMap :=
  ((releaseMap D.m D.o).comp D.U).comp ⟨fun g => D.o && g D.tgt, fun g => g⟩

/-! ## §2. ★★★★★★ THE CANCELLATION -/

/-- **★★★★★★ THE THREE SIGNS CANCEL.**

Release kickback, sign-free interval, conditional `Z` — the total sign is `false` on every reached
state.  This is the phase obligation for a deferred vent, and it is discharged from (★) alone. -/
theorem DeferredVent.sign_cancels (D : DeferredVent) (f : Nat → Bool) (hf : D.P f) :
    D.map.sg f = false := by
  show Bool.xor (Bool.xor ((releaseMap D.m D.o).sg f) (D.U.sg ((releaseMap D.m D.o).pm f)))
        (D.o && (D.U.pm ((releaseMap D.m D.o).pm f)) D.tgt) = false
  simp only [releaseMap]
  rw [D.hU f hf, D.hrestore f hf]
  cases (D.o && f D.m) <;> rfl

/-- …so a deferred vent IS a `GadgetCert`, on the reached states, with no further hypothesis. -/
def DeferredVent.cert (D : DeferredVent) : GadgetCert where
  map := D.map
  Pre := D.P
  Rel := fun f g => g = D.U.pm (update f D.m false)
  value := fun _ _ => rfl
  phase := fun f hf => D.sign_cancels f hf

/-- The certificate's guarantee determines its output, so unlike `powerProductCert` a deferred vent
CAN close a chain. -/
theorem DeferredVent.cert_rel_determines (D : DeferredVent) (f g : Nat → Bool)
    (h : D.cert.Rel f g) : g = D.U.pm (update f D.m false) := h

/-! ## §3. ⚠ THE PER-CELL MODEL IS THE `U = id` SPECIAL CASE — and it is the degenerate one -/

/-- **⚠★★★★★ WITH NO INTERVAL, (★) COLLAPSES TO THE VACUOUS CASE.**

Take `U = id` and `tgt = m`, which is what the per-cell `releaseVentCert` assumes and what the frozen
program's indices look like BEFORE noticing that `unloop3` sits in between.  Then (★) reads
`(update f m false) m = f m`, i.e. `f m = false`: the precondition excludes every state whose released
wire is set — exactly `release_alone_forces_degenerate_Pre`.

⇒ the interval is not a technicality.  It is the only reason the correction can be non-degenerate,
which is why the frozen program places the vent after a recomputation rather than after the release. -/
theorem identity_interval_forces_clear_wire (m : Nat) (o : Bool) (P : (Nat → Bool) → Prop)
    (hU : ∀ f, P f → (SMap.id).sg (update f m false) = false)
    (hrestore : ∀ f, P f → ((SMap.id).pm (update f m false)) m = f m)
    (f : Nat → Bool) (hf : P f) : f m = false := by
  have := hrestore f hf
  simpa [SMap.id, update] using this.symm

/-! ## §4. NON-VACUITY — a JOINTLY satisfiable witness, instantiated into the structure

⚠ The two conditions are proved here by BUILDING a `DeferredVent`, not by proving them separately.
That is the discipline this development had to learn: `SignedVentClosure`'s original witness proved
its conjuncts in isolation and the constructor they were supposed to feed was uninhabitable. -/

/-- The interval that makes the vent work: recompute the value onto `tgt` from a surviving wire.
Sign-free, as every value computation is. -/
def restoreFrom (src tgt : Nat) : SMap :=
  ⟨fun _ => false, fun g => update g tgt (g src)⟩

/-- The reached set: the released wire is a copy of the surviving wire. -/
def copiesWire (m src : Nat) : (Nat → Bool) → Prop := fun f => f m = f src

/-- **★★★★★ THE WITNESS — with `tgt = m`, as in the frozen program.**

Two distinct wires: `m` is measured out, `src` survives and holds the same bit, and the interval
copies `src` back onto `m`.  Both conditions hold, and the structure is CONSTRUCTED, so they are
jointly satisfiable by inspection of the term. -/
def ventWitness (m src : Nat) (hne : src ≠ m) : DeferredVent where
  m := m
  tgt := m
  o := true
  U := restoreFrom src m
  P := copiesWire m src
  hU := fun _ _ => rfl
  hrestore := fun f hf => by
    show (update (update f m false) m ((update f m false) src)) m = f m
    rw [show (update (update f m false) m ((update f m false) src)) m
          = (update f m false) src from by simp [update]]
    rw [show (update f m false) src = f src from by simp [update, hne]]
    exact hf.symm

/-- **★ THE WITNESS ACCEPTS A SET WIRE** — so the certificate covers the states a release exists to
handle, which the degenerate per-cell form could not. -/
theorem ventWitness_accepts_set_wire (m src : Nat) (hne : src ≠ m) :
    (ventWitness m src hne).P (fun _ => true) ∧ (fun _ : Nat => true) m = true :=
  ⟨rfl, rfl⟩

/-- …and its sign really does cancel there, which is the whole claim. -/
theorem ventWitness_sign_cancels (m src : Nat) (hne : src ≠ m) :
    (ventWitness m src hne).map.sg (fun _ => true) = false :=
  (ventWitness m src hne).sign_cancels (fun _ => true) rfl

/-- **★ ATTRIBUTABLE NEGATIVE CONTROL — `hne` IS LOAD-BEARING.**

If the "surviving" wire IS the released wire, the interval copies the RESET value back and the
restoration fails on exactly the states that matter.  So the witness is not an accident of a
degenerate index choice. -/
theorem ventWitness_hne_is_load_bearing (m : Nat) (f : Nat → Bool) (hf : f m = true) :
    ((restoreFrom m m).pm (update f m false)) m ≠ f m := by
  show (update (update f m false) m ((update f m false) m)) m ≠ f m
  rw [show (update (update f m false) m ((update f m false) m)) m
        = (update f m false) m from by simp [update]]
  simp [update, hf]

/-- **★ AND THE SIGN-FREEDOM OF THE INTERVAL IS LOAD-BEARING** — an interval carrying its own sign
breaks the cancellation even when (★) holds, so `hU` is not decoration. -/
theorem interval_sign_is_load_bearing (m : Nat) (f : Nat → Bool) (hf : f m = true) :
    Bool.xor (Bool.xor (true && f m) true) (true && f m) = true := by
  simp [hf]

-- ★ THE TWO LISTS, PINNED — so the "only three are atomic" claim in the header can be checked
-- against the frozen environment rather than taken on trust.
#guard g25Reach.filter isReleasePaired
        == ["powerProductRelease", "lookupPP", "ventPhaseup", "gLoop1", "gLoop3Step", "gLoop4Step",
            "gUnloop3Step", "gLoop3", "gLoop4", "gUnloop3"]
-- ⚠ 18 → 19 WHEN `gidneyModAddBackRec` ENTERED THE REACHABLE SET (41 → 42).  MEASURED, not
--   assumed: the `isReleasePaired == 10` and `isVentOnly == 1` guards are UNCHANGED and still
--   pass, and `SignedObligationRegistry` pins the measured class at 30, so 30 − 10 − 1 = 19.
#guard (g25Reach.filter isReleaseOnly).length == 19

#verify_clean DeferredVent.sign_cancels
#verify_clean DeferredVent.cert_rel_determines
#verify_clean identity_interval_forces_clear_wire
#verify_clean ventWitness_accepts_set_wire
#verify_clean ventWitness_sign_cancels
#verify_clean ventWitness_hne_is_load_bearing
#verify_clean interval_sign_is_load_bearing

end FormalRV.Shor.ProgramAdapters.SignedBasis
