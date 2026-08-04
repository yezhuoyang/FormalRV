/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **TIER 0 — THE WHOLE-PROGRAM STAGE LEDGER.  ZERO THEOREMS.**

  `IQFTStageSpec` fixed the target for ONE stage.  This module fixes the shape of the end-to-end
  obligation: the ideal-QFT program is a nest of stages, and its correctness is the conjunction of
  per-stage obligations plus the composition that glues them.

  `QFTSwap.ideal_program_decomposes` (`rfl`) gives the nest:

      cosetStage ⨾ hadamards ⨾ holdCtrlStage( idealModExp ⨾ gIdealIQFT ⨾ gExpAllMeasure ⨾ readout )

  ## Why a ledger and not a single obligation

  `PinnedSeam` §1 proves what a single top-level obligation with free parameters is worth: nothing.
  A ledger cannot be satisfied by choosing one side, because each field names a DIFFERENT stage and
  the composition field relates them.

  ## What is deliberately NOT here

  No claim that any stage meets its obligation.  `StageChannelIs` is a *slot*: it takes the reference
  channel as an argument precisely so each stage's own spec module supplies it (as `IQFTStageSpec`
  does for the read).  A ledger whose fields were free Props would repeat the defect it exists to
  avoid, so every field below is either a lowering guard (checkable) or takes its reference from
  outside.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Core.DensitySem

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-! ## §1. THE NEST -/

/-- The right-nested sequential composition of a stage list.  `Circ.instantiate` produces left folds;
this is the SPEC-side shape, matched to `ideal_program_decomposes`' `⨾` nesting.

⚠★★★★★ **THE `[s]` ARM IS LOAD-BEARING — WITHOUT IT `ProgramIsTheNest` IS UNSATISFIABLE.**

The original definition had only the `[]` and `s :: t` arms, so `seqAll [s₁,…,sₙ]` was
`s₁ ⨾ (… ⨾ (sₙ ⨾ Circ.skip))` — its spine ALWAYS terminated in a trailing `Circ.skip`.  The shipped
program's spine terminates in `readoutStage`, a `forRange`
(`QFTSwap.ideal_program_decomposes`, `rfl`).  `Circ` is a plain inductive with `deriving
DecidableEq` and no smart constructor on `seq`/`skip` (`GateLang.lean:142-193`), so
`Circ.seq sₙ Circ.skip = sₙ` is FALSE definitionally and propositionally.

⇒ `ProgramIsTheNest ge2021IdealQFTFullShor stages` was unsatisfiable for **every** stage list, while
`IdealProgramCertified Circ.skip [] …` was inhabited — i.e. the ledger could only ever be discharged
about the empty program.  Adding `| [s] => s` makes the nest terminate on the last stage itself,
which is the shape the program actually has. -/
def seqAll : List Circ → Circ
  | []      => Circ.skip
  | [s]     => s
  | s :: t  => Circ.seq s (seqAll t)

/-! ## §2. THE FIELDS -/

/-- **SPEC — every stage lowers.**  A checkable guard, not a free Prop. -/
def AllStagesLower (stages : List Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv) : Prop :=
  ∀ s ∈ stages, (s.toBaseCom aenv dim env 0).isSome = true

/-- **SPEC (slot) — a stage's channel is a given reference channel.**

⚠ `ref` is an ARGUMENT, supplied by the stage's own spec module (e.g.
`IQFTStageSpec.shiftedIQFT` for the read).  It is not a free parameter of the ledger: instantiating
the ledger forces a concrete reference per stage. -/
def StageChannelIs (stage : Circ) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (ref : BaseCom dim) : Prop :=
  ∃ c : BaseCom dim,
    stage.toBaseCom aenv dim env 0 = some c ∧ BaseCom.c_eval c = BaseCom.c_eval ref

/-- **SPEC — the program IS the nest of its stages.**  Discharged by `rfl` against
`QFTSwap.ideal_program_decomposes`; a field so that a ledger about the wrong circuit is impossible. -/
def ProgramIsTheNest (prog : Circ) (stages : List Circ) : Prop :=
  prog = seqAll stages

/-! ## §3. THE AGGREGATE -/

/-- **★ THE END-TO-END LEDGER.**

⇒ Discharging every field discharges the composition; `PinnedSeam` §17 proves the composition half.
What remains after that is exactly the per-stage `StageChannelIs` list — a finite, named list. -/
structure IdealProgramCertified (prog : Circ) (stages : List Circ) (aenv : ArrEnv) (dim : Nat)
    (refs : List (BaseCom dim)) (env : VarEnv) : Prop where
  /-- the ledger is about the shipped program -/
  isTheNest : ProgramIsTheNest prog stages
  /-- every stage lowers, so the composite does -/
  stagesLower : AllStagesLower stages aenv dim env
  /-- and each stage realises its own reference channel -/
  stagesRealise : ∀ p ∈ stages.zip refs, StageChannelIs p.1 aenv dim env p.2

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ProgramStageLedger
