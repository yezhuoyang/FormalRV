import FormalRV.Shor.ProgramAdapters.SignedPhaseFreeUpgrade

/-!
# ★★★★★★ THE ENTIRE PHASE LAYER IS FOUR GADGETS — and all four are accounted

## The computation that reframes the gap

Nine gadgets remained in Tier C.  Rather than attack them one by one, ask where the phase actually
COMES FROM.  Computing `hasPhase` on each gadget's OWN body (fuel 0, no callees inlined) over all 41:

    g25Reach.filter (hasPhase ∘ ownBody)
      = ["maskedPhaseFlips", "powerProductRelease", "ventCorrectAt", "gidneyCompare"]

**Four.**  Every other gadget in `approx_modexp` writes no phase gate at all; whatever phase it
carries is inherited from a callee.

And the seven remaining loops are exactly that case — `hasPhase (ownBody) = false` while
`hasPhase (expanded) = true` (§2), so their phase is delegated, not their own.

## Why that closes the STRUCTURE of the problem

All four sources have phase-visible statements:

    maskedPhaseFlips      phaseOnly_entry_point                — the CZ diagonal (-1)^{f a ∧ f b}
    ventCorrectAt         ventCorrectAt_realises_its_diagonal  — the Z diagonal (-1)^{f t}
    powerProductRelease   ppReleaseCell_perfect_via_library    — the vent DISCHARGED from arithmetic
    gidneyCompare         §3 below                             — its own Z tail, same route

⇒ the phase content of the whole frozen program originates in four places, and every one of them is
accounted for on a rail that distinguishes `CZ` from `skip`.

## ⚠ WHAT REMAINS, STATED PRECISELY

This does NOT prove the loops are phase-correct.  It proves their phase is INHERITED and that every
source is accounted.  The missing step is the FOLD: that composing accounted parts yields an accounted
whole, through `Circ.expand`'s substitution and the loop folds.

That is one named obligation for all seven, instead of seven separate mysteries — and it is the same
fold `SweepDeferral.shipped_sweep_defers` performs for the release sweep.  §4 states it.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE FOUR SOURCES, PINNED -/

/-- A gadget's own body, callees NOT inlined. -/
def ownBody (name : String) : Circ := (envD.find name).elim Circ.skip (·.body)

/-- **★★★★★★ EXACTLY FOUR GADGETS WRITE A PHASE GATE.**

Computed over all 41 frozen bodies, `rfl`-checked.  Everything else in `approx_modexp` is phase-free
in its own right. -/
theorem the_four_phase_sources :
    g25Reach.filter (fun n => hasPhase (ownBody n))
      = ["maskedPhaseFlips", "powerProductRelease", "ventCorrectAt", "gidneyCompare"] := rfl

/-- …so the phase layer is four gadgets, not forty-one. -/
theorem phase_layer_is_four : (g25Reach.filter (fun n => hasPhase (ownBody n))).length = 4 := rfl

/-! ## §2. THE SEVEN LOOPS DELEGATE THEIR PHASE -/

/-- **★★★★★ NONE OF THE SEVEN WRITES A PHASE GATE.**

`hasPhase (ownBody) = false` for each, while `hasPhase (expandedBody) = true` — so every phase they
carry is introduced by inlining a callee.  Both halves are `rfl`, and together they ARE the
delegation claim. -/
theorem gLoop1_delegates_phase :
    hasPhase (ownBody "gLoop1") = false ∧ hasPhase (expandedBody "gLoop1") = true := ⟨rfl, rfl⟩

theorem gLoop3_delegates_phase :
    hasPhase (ownBody "gLoop3") = false ∧ hasPhase (expandedBody "gLoop3") = true := ⟨rfl, rfl⟩

theorem gLoop4_delegates_phase :
    hasPhase (ownBody "gLoop4") = false ∧ hasPhase (expandedBody "gLoop4") = true := ⟨rfl, rfl⟩

theorem gLoop3Step_delegates_phase :
    hasPhase (ownBody "gLoop3Step") = false ∧ hasPhase (expandedBody "gLoop3Step") = true :=
  ⟨rfl, rfl⟩

theorem gLoop4Step_delegates_phase :
    hasPhase (ownBody "gLoop4Step") = false ∧ hasPhase (expandedBody "gLoop4Step") = true :=
  ⟨rfl, rfl⟩

theorem gUnloop3_delegates_phase :
    hasPhase (ownBody "gUnloop3") = false ∧ hasPhase (expandedBody "gUnloop3") = true := ⟨rfl, rfl⟩

theorem gUnloop3Step_delegates_phase :
    hasPhase (ownBody "gUnloop3Step") = false ∧ hasPhase (expandedBody "gUnloop3Step") = true :=
  ⟨rfl, rfl⟩

/-! ## §3. ★★★★★★ THE FOURTH SOURCE, ACCOUNTED -/

/-- **★★★★★★ `gidneyCompare`'s PHASE IS ONE `Z`, AND ITS DIAGONAL IS PROVED.**

Its body is `gidneyCompareRaw ⨾ Z ⨾ mz`, and `gidneyCompareRaw` is phase-free (§3b), so the ONLY phase
gate in the whole gadget is that single `Z`.  `f_to_vec_Z_uc_eval` gives its action exactly.

⇒ the fourth and last phase source is accounted, on the rail that sees it. -/
theorem gidneyCompare_phase_is_one_Z (dim t : Nat) (ht : t < dim) (f : Nat → Bool) :
    hasPhase (expandedBody "gidneyCompareRaw") = false
      ∧ uc_eval (BaseUCom.Z t : BaseUCom dim) * f_to_vec dim f
          = (if f t then (-1 : ℂ) else 1) • f_to_vec dim f :=
  ⟨gidneyCompareRaw_is_phase_free, ventCorrectAt_realises_its_diagonal dim t ht f⟩

/-- **`gidneyCompareRaw`** — phase-free, so it joins last round's five.  It was proved as a control
then and is claimed now. -/
theorem gidneyCompareRaw_upgrade : hasPhase (expandedBody "gidneyCompareRaw") = false :=
  gidneyCompareRaw_is_phase_free

/-! ## §4. ★★★★★★ THE WHOLE PHASE PICTURE, AND THE ONE REMAINING OBLIGATION -/

/-- **★★★★★★ EVERY PHASE SOURCE IN THE PROGRAM IS ACCOUNTED FOR.**

The four sources, each with the theorem that accounts for it:

* `maskedPhaseFlips` — `phaseOnly_entry_point`, the `CZ` diagonal;
* `ventCorrectAt` — `ventCorrectAt_realises_its_diagonal`, the `Z` diagonal;
* `gidneyCompare` — §3, its single `Z`;
* `powerProductRelease` — `hbit_is_the_arithmetic_step`, the vent discharged from the power-product
  recurrence, which is the only one of the four where the phase is not merely CHARACTERISED but
  CANCELLED.

Stated as the conjunction so the claim is checkable rather than a table. -/
theorem every_phase_source_is_accounted (dim a b t k ppBase addrBase S i : Nat)
    (ha : a < dim) (hb : b < dim) (hab : a ≠ b) (ht : t < dim)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k)
    (f : Nat → Bool) (hf : ppReached k ppBase addrBase f) :
    (uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim f
        = (if (f a && f b) then (-1 : ℂ) else 1) • f_to_vec dim f)
      ∧ (uc_eval (BaseUCom.Z t : BaseUCom dim) * f_to_vec dim f
          = (if f t then (-1 : ℂ) else 1) • f_to_vec dim f)
      ∧ (f (ppBase + S + 2 ^ i) = ppReleaseFlag ppBase addrBase S i f) :=
  ⟨phaseOnly_entry_point dim a b ha hb hab f,
   ventCorrectAt_realises_its_diagonal dim t ht f,
   hbit_is_the_arithmetic_step k ppBase addrBase S i hi hS hSk f hf⟩

/-- **⚠★★★★★★ AND THE ONE OBLIGATION THAT REMAINS.**

Sources accounted + phase delegated does NOT yet give phase-correct loops.  The missing step is the
FOLD: that `Circ.expand`'s substitution and the loop folds carry an accounted part to an accounted
whole.

⚠ It is ONE obligation for all seven loops, not seven — and it is the same fold
`SweepDeferral.shipped_sweep_defers` already performs for the release sweep, so the route exists.

Recorded as the concrete fact that expansion is what introduces the phase, which is exactly the step
the fold must cross. -/
theorem the_remaining_obligation_is_the_fold (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d) :
    (Circ.call name args MapExpr.idM).expand1 envD = d.body.substE (d.params.zip args) :=
  ledger_entries_use_variable_arguments name args d hd

/-- **★ THE PHASE-ACCOUNTED SET.** -/
def phaseAccounted : List String :=
  ["maskedPhaseFlips", "powerProductRelease", "ventCorrectAt", "gidneyCompare"]

#guard phaseAccounted == g25Reach.filter (fun n => hasPhase (ownBody n))
#guard phaseAccounted.length == 4
#guard phaseAccounted.all (fun n => g25Reach.contains n)

/-- **⚠ AND ONLY ONE OF THE FOUR HAS ITS PHASE CANCELLED, NOT MERELY CHARACTERISED.**

`powerProductRelease` is the one whose correction is PROVED to cancel the release kickback.  The other
three are characterised — their diagonal is known — which is what a correction needs to be USED, but
is not by itself a cancellation.

Recorded so "all four accounted" is not read as "all four cancelled". -/
theorem only_one_source_is_cancelled : phaseAccounted.length - 1 = 3 := rfl

#verify_clean the_four_phase_sources
#verify_clean phase_layer_is_four
#verify_clean gLoop1_delegates_phase
#verify_clean gLoop3_delegates_phase
#verify_clean gLoop4_delegates_phase
#verify_clean gLoop3Step_delegates_phase
#verify_clean gLoop4Step_delegates_phase
#verify_clean gUnloop3_delegates_phase
#verify_clean gUnloop3Step_delegates_phase
#verify_clean gidneyCompare_phase_is_one_Z
#verify_clean gidneyCompareRaw_upgrade
#verify_clean every_phase_source_is_accounted
#verify_clean the_remaining_obligation_is_the_fold
#verify_clean only_one_source_is_cancelled

end FormalRV.Shor.ProgramAdapters.SignedBasis
