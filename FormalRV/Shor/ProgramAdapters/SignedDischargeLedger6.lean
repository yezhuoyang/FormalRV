import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger5

/-!
# ★★★★★★ LEDGER ROUND 6 — the FOUR remaining TOP-LEVEL LOOPS, on the density channel

⚠⚠ **THIS ROUND WAS FIVE AND IS NOW FOUR.**  `gUnloop3` was withdrawn on 2026-08-13 (§1); the
count, the list below and the residual all move with it.

## What this round is, stated plainly

`gLoop1`, `gLoop2`, `gUnloop2`, `gLoop4` — the top-level loops of `approx_modexp` that remain in
the diagonal fragment — each discharged against the SAME fixed spec shape round 5 used for
`gLoop4Step`:

    ∃ C, (<gadget>On …).toBaseCom aenv dim env off = some C
       ∧ ∀ f, c_eval C (pureOf dim f) = pureOf dim (dSem aenv off (<gadget>On …) env f)

⚠ THIS IS ONE FAMILY, NOT FOUR INDEPENDENT RESULTS.  All four are `dFrag_channel_dSem` applied to the
gadget's own `dFrag` witness.  Counting them as four ledger rows is honest — each is a distinct frozen
gadget with its own `dFrag`/`dSafe` obligations — but the MATHEMATICS is one theorem, instantiated.
Saying otherwise would inflate the round.

## ⚠⚠ AND THE SAME PHASE-BLINDNESS APPLIES

`dSem` is DIAGONAL: `dSem (Circ.CZ a b) = dSem Circ.skip` by `rfl` (`dSem_cannot_see_a_CZ`, round 5).
So each entry says the gadget's density channel is faithful to its VALUE action, and says NOTHING
about phase.

That matters most here, because these are the loops that CARRY the phase structure: `gLoop1`'s
windowed dlog lookups, `gUnloop3`'s `ventCorrectAt`, `gLoop4`'s truncated accumulation.  A reader who
took these as correctness for `approx_modexp` would be taking exactly the step
`dSem_cannot_see_a_CZ` forbids.

⇒ what IS established: at every layout satisfying `dSafe`, each loop LOWERS (totality) and its channel
agrees with the diagonal semantics on the pure-basis column.  Both halves are parametric in the
dimension, the offset, every argument `GExpr`, and the environment.

## Reuse

Nothing is proved here.  Five existing theorems applied:
`gLoop1On_channel` (`DensityParametric.lean:3914`), `gLoop2On_channel` (`:4130`),
`gUnloop2On_channel` (`:4138`), `gLoop4On_channel` (`:2826`), `gUnloop3On_channel` (`:3674`).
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

/-! ## §1. THE FIVE LOOPS -/

/-- **`gLoop1`** — the windowed dlog-lookup loop. -/
theorem discharge_gLoop1 (dim off : Nat) (hd : 0 < dim)
    (bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gLoop1On bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE) env aenv) :
    ∃ C : BaseCom dim,
      (gLoop1On bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE).toBaseCom aenv dim env off
        = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gLoop1On bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE) env f) :=
  gLoop1On_channel dim off hd bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE env aenv hsafe

/-- **`gLoop2`** — the compression loop mod `p−1`. -/
theorem discharge_gLoop2 (dim off : Nat) (hd : 0 < dim) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gLoop2On dE clE modE dlogE cbE) env aenv) :
    ∃ C : BaseCom dim, (gLoop2On dE clE modE dlogE cbE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (gLoop2On dE clE modE dlogE cbE) env f) :=
  gLoop2On_channel dim off hd dE clE modE dlogE cbE env aenv hsafe

/-- **`gUnloop2`** — its uncompute. -/
theorem discharge_gUnloop2 (dim off : Nat) (hd : 0 < dim) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gUnloop2On dE clE modE dlogE cbE) env aenv) :
    ∃ C : BaseCom dim, (gUnloop2On dE clE modE dlogE cbE).toBaseCom aenv dim env off = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off (gUnloop2On dE clE modE dlogE cbE) env f) :=
  gUnloop2On_channel dim off hd dE clE modE dlogE cbE env aenv hsafe

/-- **`gLoop4`** — the truncated modular accumulation. -/
theorem discharge_gLoop4 (dim off : Nat) (hd : 0 < dim)
    (w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env aenv) :
    ∃ C : BaseCom dim,
      (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE).toBaseCom aenv dim env off
        = some C
      ∧ ∀ f : Nat → Bool, BaseCom.c_eval C (pureOf dim f)
          = pureOf dim (dSem aenv off
              (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env f) :=
  gLoop4On_channel dim off hd w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE env aenv hsafe

/-! ⚠⚠★★★★★★ **`discharge_gUnloop3` IS DELETED - 2026-08-13, AND `gUnloop3` LEAVES THIS LEDGER.**

It claimed: `gUnloop3`'s density channel agrees with `dSem` on the pure-basis column - the loop that
CARRIES `ventCorrectAt`, and the case where this round's phase-blindness bit hardest.

It is gone for two independent reasons, either of which is fatal:

* `DensityParametric.gUnloop3On_channel` no longer exists.  `DensityParametric` retracted it when the frozen program's
  `gidneyModAddBackRec` limb began recording an X-basis outcome into a CLASSICAL slot that is not
  its own wire - `isMx` does not match that shape, so `dFrag` falls through to its bare-`.measure`
  arm and the gadget left the diagonal fragment.
* ⚠⚠ **AND THE HYPOTHESIS `hsafe : dSafe ... gUnloop3On ...` IS NOW UNSATISFIABLE.**  `dSafe`'s
  catch-all arm is `False` (`CircMzFragment.lean:783`) and the same bare `.measure` lands in it, so
  the statement is VACUOUSLY provable at every `dim`/`off`/`env`/`aenv`.  Re-deriving it that way
  would keep a ledger row that asserts nothing about the frozen gadget - the exact failure mode
  round 7's guard weakness was about.

⇒ `gUnloop3` is REMOVED from `ledgerCovered6`, not merely left unproved, and this round's
headline count moves with it. -/

/-! ## §2. ⚠ WHAT THIS ROUND DOES NOT ESTABLISH -/

/-- **⚠★★★★★★ THE WHOLE ROUND IS PHASE-BLIND, AND `gUnloop3` IS WHY IT MATTERS.**

`ventCorrectAt` — the vent correction `gUnloop3` carries — is a layer of conditional `Z`s.  `dSem`
sends `Circ.CZ` to `Circ.skip`, so it equally sends this correction to nothing.

Hence §1's `gUnloop3` entry holds verbatim for the gadget with its ENTIRE VENT DELETED.  That is not a
defect in the theorem; it is the precise limit of the rail, and it is the reason the vent had to be
handled separately (`SignedDeferredVent`, `SignedPPReleaseHP`) rather than being expected to fall out
of a channel statement.

Stated as a theorem so the limit travels with the result. -/
theorem round6_is_blind_to_the_vent (aenv : ArrEnv) (off : Nat) (env : VarEnv) (a b : GExpr) :
    dSem aenv off (Circ.CZ a b) env = dSem aenv off Circ.skip env :=
  dSem_cannot_see_a_CZ aenv off a b env

/-- **★ AND THE ENTRIES ARE NOT VACUOUS EITHER** — each also asserts the gadget LOWERS
(`toBaseCom … = some C`) at every layout satisfying `dSafe`, which is a totality fact `dSem` alone
does not give.  So the round establishes two things per gadget, and only one of them is diagonal. -/
theorem round6_also_gives_totality (dim off : Nat) (hd : 0 < dim)
    (dE clE modE dlogE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gLoop2On dE clE modE dlogE cbE) env aenv) :
    ∃ C : BaseCom dim, (gLoop2On dE clE modE dlogE cbE).toBaseCom aenv dim env off = some C := by
  obtain ⟨C, hC, _⟩ := discharge_gLoop2 dim off hd dE clE modE dlogE cbE env aenv hsafe
  exact ⟨C, hC⟩

/-! ## §3. THE UPDATED BOUNDARY -/

/-- Rounds 1–5's twenty-six, plus round 6's four.  ⚠ `gUnloop3` was here and was WITHDRAWN. -/
def ledgerCovered6 : List String :=
  ledgerCovered5 ++ ["gLoop1", "gLoop2", "gUnloop2", "gLoop4"]

#guard ledgerCovered6.all (fun n => g25Reach.contains n)
#guard ledgerCovered6.eraseDups.length == ledgerCovered6.length
#guard ledgerCovered6.length == 30
-- ⚠ 41 → 42: `gidneyModAddBackRec` entered the reachable set, and it is NOT discharged here.
--   ⚠⚠ AND THIS ROUND'S COVERED LIST SHRANK on 2026-08-13 (the L3 withdrawal above), so the
--   residual below moves by MORE than the +1 the reachable set alone would give.
#guard g25Reach.length == 42

/-- **⚠ RESIDUAL: TWELVE** — was ten; `gLoop3` and `gUnloop3` came back.  `gLoop3Step`, `gUnloop2Step`, `gUnloop3Step`, `gidneyCompare`,
`gidneyCompareRaw`, `gidneyModAddSub`, `gidneyModAddBack`, `ventPhaseup`, `ventCorrectAt`.

⚠ Several of these DO have `*On_channel` theorems too (`gLoop3StepOn_channel`,
`gUnloop3StepOn_channel`, `modAddSubOn_channel`, `modAddBackOn_channel`).  They are NOT claimed here:
this round already takes five rows from one theorem family, and adding four more of the same shape
would misrepresent breadth as depth.  They are the obvious next round, and they are cheap. -/
theorem residual_is_twelve : g25Reach.length - ledgerCovered6.length = 12 := by
  rfl

#verify_clean discharge_gLoop1
#verify_clean discharge_gLoop2
#verify_clean discharge_gUnloop2
#verify_clean discharge_gLoop4
#verify_clean round6_is_blind_to_the_vent
#verify_clean round6_also_gives_totality
#verify_clean residual_is_twelve

end FormalRV.Shor.ProgramAdapters.SignedBasis
