/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest
  ═══════════════════════════════════════════════════════
  ★★★★★★ **THE STAGE LEDGER'S `isTheNest` FIELD, DISCHARGED AT THE SHIPPED PROGRAM.**

  `GE2021SpecBackbone.IdealProgramCertified` has three fields; the first, `isTheNest`, is what makes
  a ledger about the WRONG circuit impossible.  Until now it had never been instantiated — and it
  could not have been:

  ⚠ **`ProgramIsTheNest` WAS UNSATISFIABLE AT THIS PROGRAM, FOR EVERY STAGE LIST.**  `seqAll`
  originally had only the `[]` and `s :: t` arms, so `seqAll [s₁,…,sₙ]` was
  `s₁ ⨾ (… ⨾ (sₙ ⨾ Circ.skip))` — a spine ALWAYS ending in a trailing `Circ.skip`.  The shipped
  program's spine ends in `readoutStage`, a `forRange` (`QFTSwap.ideal_program_decomposes`, `rfl`).
  `Circ` is a plain inductive with `deriving DecidableEq` and no smart constructor on `seq`/`skip`,
  so `Circ.seq sₙ Circ.skip = sₙ` is false definitionally and propositionally.  Meanwhile
  `IdealProgramCertified Circ.skip [] …` WAS inhabited — the ledger could be discharged only about
  the empty program, which is the exact degeneracy it was written to exclude.

  §3 records the witness of that: `readoutStage ≠ Circ.skip`.  With `seqAll`'s `| [s] => s` arm the
  nest terminates on the last stage itself, and §2's `rfl` goes through.

  ⚠ SCOPE.  This discharges `isTheNest` ONLY.  `stagesLower` and `stagesRealise` remain open, and
  `stagesRealise` in particular must take each stage's reference from that stage's own spec module —
  never as a free parameter of the ledger.  Note also that the ideal read stage's reference is NOT
  `IQFTStageSpec.shiftedIQFT`: see `IQFTStageSpec` §1b, where it is repaired to `idealReadRef`.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap
import FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GateLang.GExpr
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.QFTSwap
open FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone

set_option autoImplicit false

/-! ## §1. THE STAGE LIST

Eight stages, in the order the program writes them.  Every entry that has a name in `QFTSwap` is
that name — the two anonymous ones are the coset preparations, which `QFTSwap.cosetStage` writes as
a continuation transformer rather than as values. -/

/-- The ideal-QFT program's stages, as data. -/
def idealStages : List Circ :=
  [ Circ.call "cosetPrepFromZero"
      [var "bits", var "cm", var "N", var "Ninv", lit 1, var "pBase", var "accBase", var "addBase"] MapExpr.idM
  , Circ.call "cosetPrepFromZero"
      [var "bits", var "cm", var "N", var "Ninv", lit 0, var "wBase", var "accBase", var "addBase"] MapExpr.idM
  , Circ.call "hadamards" [var "expWire", mul (var "numMults") (var "wExp")] MapExpr.idM
  , Circ.X (var "ctrl")
  , idealModExp
  , Circ.call "gIdealIQFT" [var "wExp", var "expWire", var "numMults", var "nA"] MapExpr.idM
  , Circ.call "gExpAllMeasure" [var "wExp", var "expWire", var "recBase", var "numMults"] MapExpr.idM
  , readoutStage ]

/-! ## §2. ★★★★★★ THE DISCHARGE -/

/-- **★★★★★★ THE SHIPPED PROGRAM IS THE NEST OF ITS EIGHT STAGES.**

`rfl` against `ge2021IdealQFTFullShor` itself, so the ledger cannot be about a copy of the program.
This is `IdealProgramCertified`'s `isTheNest` field, discharged. -/
theorem ideal_program_is_the_nest :
    ProgramIsTheNest FormalRV.Shor.Program.GE2021IdealQFT.ge2021IdealQFTFullShor idealStages := rfl

/-- The count, so a silently-shortened list is visible. -/
theorem idealStages_length : idealStages.length = 8 := rfl

/-! ## §3. ⚠ WHY THE `[s]` ARM IS LOAD-BEARING — the witness -/

/-- **★★★★★ THE TERMINAL STAGE IS NOT `Circ.skip`.**

This is precisely what made the original `seqAll` unable to describe this program: its nest always
ended `… ⨾ Circ.skip`, and `readoutStage` is a `forRange`.  Distinct constructors. -/
theorem readoutStage_is_not_skip : readoutStage ≠ Circ.skip :=
  fun h => Circ.noConfusion h

/-- …and the last entry of the stage list really is that stage, so §3's witness is about the list
§2 uses rather than about a stage that happens to be lying around. -/
theorem idealStages_last : idealStages.getLast? = some readoutStage := rfl

/-- **⚠ ANTI-VACUITY — the nest is not the empty program.**

`empty_ledger_says_only_that_skip_lowers` (`PinnedSeam`) records that the ledger is trivially
satisfiable at `stages = []`, where `seqAll [] = Circ.skip`.  §2 is therefore paired with the fact
that THIS nest is not that one. -/
theorem nest_is_not_skip : seqAll idealStages ≠ Circ.skip := by
  rw [← ideal_program_is_the_nest]
  exact fun h => Circ.noConfusion h

/-- …and the stage list is not the empty one, which is the other half of the same guard. -/
theorem idealStages_ne_nil : idealStages ≠ [] := by
  intro h
  exact absurd (congrArg List.length h) (by rw [idealStages_length]; exact fun hh => by cases hh)

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest.ideal_program_is_the_nest
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest.idealStages_length
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest.readoutStage_is_not_skip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest.idealStages_last
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest.nest_is_not_skip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.StageNest.idealStages_ne_nil
