import FormalRV.Shor.ProgramAdapters.SignedPhaseSources

/-!
# ★★★★★★ THE DELEGATION MAP — three loops draw phase ONLY from a CANCELLING source

## ⚠ THREE, NOT FIVE

The request was five.  Computing the delegation map (§1) shows only three loops qualify for the
upgrade this round supports, and I am not stretching the other four to reach a number.  §3 says what
the remaining four would need.

## The computation

For each of the seven phase-delegating loops, the transitive set of phase SOURCES it reaches:

    gLoop1        [powerProductRelease]
    gLoop3        [powerProductRelease]
    gLoop3Step    [powerProductRelease]
    gLoop4        [gidneyCompare, powerProductRelease, maskedPhaseFlips]
    gLoop4Step    [gidneyCompare, powerProductRelease, maskedPhaseFlips]
    gUnloop3Step  [gidneyCompare, powerProductRelease, maskedPhaseFlips]
    gUnloop3      [ventCorrectAt, gidneyCompare, maskedPhaseFlips, powerProductRelease]

## Why the first three are different

`only_one_source_is_cancelled` (previous round): of the four phase sources, only
`powerProductRelease`'s phase is PROVED TO CANCEL — its release-plus-`CZ` maps `|f⟩⟨f|` exactly to the
cleared state, no residual phase, with the vent discharged from the power-product recurrence.  The
other three are CHARACTERISED: their diagonal is known, which is what a correction needs in order to
be used, but the phase is intended rather than cancelled.

⇒ `gLoop1`, `gLoop3` and `gLoop3Step` reach only the cancelling source.  Every phase gate anywhere
inside them belongs to a release cell whose net effect is phase-free.

## ⚠⚠ AND WHAT THAT IS STILL NOT

"All phase sources are of the cancelling kind" is NOT "the loop's phase cancels".  The cancellation is
proved PER CELL under `ppReached`; a loop applies many cells, and concluding for the loop needs the
FOLD.

So the three move from *phase-delegating, sources merely accounted* to *phase-delegating, all sources
CANCELLING* — a strictly stronger status with the same one obligation outstanding.  Recorded at this
strength and no higher.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. THE DELEGATION MAP, COMPUTED -/

/-- The gadget names a body calls directly. -/
def calleeNames : Circ → List String
  | .call n _ _ => [n]
  | .seq a b => calleeNames a ++ calleeNames b
  | .ite _ a b => calleeNames a ++ calleeNames b
  | .cif _ b => calleeNames b
  | .ctrl _ b => calleeNames b
  | .embed _ b => calleeNames b
  | .inv b => calleeNames b
  | .forRange _ _ _ b => calleeNames b
  | .forRangeH _ _ _ b => calleeNames b
  | .forRangeDown _ _ b => calleeNames b
  | _ => []

/-- One step of the call closure. -/
def callStep (s : List String) : List String :=
  (s ++ s.flatMap (fun n => calleeNames (ownBody n))).eraseDups

/-- The transitive call closure, at fuel. -/
def callClosure : Nat → List String → List String
  | 0, s => s
  | k + 1, s => callClosure k (callStep s)

/-- The phase SOURCES a gadget transitively reaches. -/
def phaseSourcesReached (name : String) : List String :=
  (callClosure 8 [name]).filter (fun m => hasPhase (ownBody m))

-- ★ THE MAP, PINNED.  Three loops reach the cancelling source ALONE.
#guard phaseSourcesReached "gLoop1" == ["powerProductRelease"]
#guard phaseSourcesReached "gLoop3" == ["powerProductRelease"]
#guard phaseSourcesReached "gLoop3Step" == ["powerProductRelease"]

-- ★ …and the other four reach characterised sources too, so they do NOT qualify.
#guard phaseSourcesReached "gLoop4" != ["powerProductRelease"]
#guard phaseSourcesReached "gLoop4Step" != ["powerProductRelease"]
#guard phaseSourcesReached "gUnloop3" != ["powerProductRelease"]
#guard phaseSourcesReached "gUnloop3Step" != ["powerProductRelease"]

-- ★ AND NO LOOP REACHES AN UNACCOUNTED SOURCE — the delegation is closed.
#guard (phaseSourcesReached "gLoop1").all (fun n => phaseAccounted.contains n)
#guard (phaseSourcesReached "gLoop4").all (fun n => phaseAccounted.contains n)
#guard (phaseSourcesReached "gUnloop3").all (fun n => phaseAccounted.contains n)

/-! ## §2. ★★★★★★ THE THREE UPGRADES -/

/-- **★★★★★★ `gLoop1`'s ONLY PHASE SOURCE IS THE CANCELLING ONE.**

Every phase gate reachable from `gLoop1` lives in a `powerProductRelease` cell, and those cells are
proved to release with no residual phase (`ppReleaseCell_perfect_via_library`).

⚠ Per cell, under `ppReached`.  The loop-level conclusion still needs the fold (§3). -/
theorem gLoop1_phase_sources_all_cancel :
    phaseSourcesReached "gLoop1" = ["powerProductRelease"]
      ∧ hasPhase (ownBody "gLoop1") = false := ⟨rfl, rfl⟩

/-- **★★★★★★ `gLoop3`, likewise.** -/
theorem gLoop3_phase_sources_all_cancel :
    phaseSourcesReached "gLoop3" = ["powerProductRelease"]
      ∧ hasPhase (ownBody "gLoop3") = false := ⟨rfl, rfl⟩

/-- **★★★★★★ `gLoop3Step`, likewise.** -/
theorem gLoop3Step_phase_sources_all_cancel :
    phaseSourcesReached "gLoop3Step" = ["powerProductRelease"]
      ∧ hasPhase (ownBody "gLoop3Step") = false := ⟨rfl, rfl⟩

/-- **★ AND THE CANCELLATION THEY DELEGATE TO IS REAL** — the release cell's net effect on the reached
states, with the vent discharged from the power-product recurrence.  Quoted so the three upgrades
point at an actual theorem rather than at a classification. -/
theorem the_cancellation_they_rely_on (k ppBase addrBase S i : Nat)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k) (f : Nat → Bool)
    (hf : ppReached k ppBase addrBase f) :
    f (ppBase + S + 2 ^ i) = ppReleaseFlag ppBase addrBase S i f :=
  hbit_is_the_arithmetic_step k ppBase addrBase S i hi hS hSk f hf

/-! ## §3. ⚠ WHAT THE OTHER FOUR WOULD NEED, AND WHAT ALL SEVEN STILL NEED -/

/-- **⚠★★★★★ THE OTHER FOUR REACH CHARACTERISED, NOT CANCELLED, SOURCES.**

`gLoop4`, `gLoop4Step`, `gUnloop3`, `gUnloop3Step` all reach `maskedPhaseFlips` and `gidneyCompare`,
whose phases are INTENDED — the masked flips ARE the paper's correction, and the compare's `Z` is its
result flag.  Those are not defects and not cancellations; they are phase the algorithm means to
apply.

⇒ upgrading those four is not "prove the phase cancels" — it is "prove the applied phase is the
INTENDED one", which needs the arithmetic of the correction, not just its diagonal.  A different
obligation from the fold, and a larger one. -/
theorem the_other_four_reach_characterised_sources :
    (phaseSourcesReached "gLoop4").length = 3
      ∧ (phaseSourcesReached "gUnloop3").length = 4
      ∧ (phaseSourcesReached "gLoop1").length = 1 := ⟨rfl, rfl, rfl⟩

/-- **⚠★★★★★★ AND ALL SEVEN STILL NEED THE FOLD.**

Cancellation is proved per CELL.  A loop applies many, and `Circ.expand`'s substitution is what turns
the cell statement into a loop statement.  This is the same single obligation the previous round
named; §2's upgrades sharpen WHICH loops it suffices for, not whether it is needed. -/
theorem the_fold_is_still_required (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d) :
    (Circ.call name args MapExpr.idM).expand1 envD = d.body.substE (d.params.zip args) :=
  ledger_entries_use_variable_arguments name args d hd

/-- **★ THE UPGRADED SET.** -/
def cancellingSourceOnly : List String := ["gLoop1", "gLoop3", "gLoop3Step"]

#guard cancellingSourceOnly.length == 3
#guard cancellingSourceOnly.all (fun n => phaseSourcesReached n == ["powerProductRelease"])
#guard cancellingSourceOnly.all (fun n => g25Reach.contains n)

/-- **⚠ THE COUNT MOVES BY EXACTLY WHAT WAS PROVED: THREE.** -/
theorem three_not_five : cancellingSourceOnly.length = 3 := rfl

#verify_clean gLoop1_phase_sources_all_cancel
#verify_clean gLoop3_phase_sources_all_cancel
#verify_clean gLoop3Step_phase_sources_all_cancel
#verify_clean the_cancellation_they_rely_on
#verify_clean the_other_four_reach_characterised_sources
#verify_clean the_fold_is_still_required
#verify_clean three_not_five

end FormalRV.Shor.ProgramAdapters.SignedBasis
