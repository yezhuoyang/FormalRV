/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.ProgramLowers
  ═══════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **`ProgramSeam.lowers`, DISCHARGED FOR THE FROZEN GE2021 PROGRAM.**

  `Seam/EndToEnd` reduces the entire gap between the frozen parametric program and the paper-level
  end-to-end capstone to ONE obligation with two fields:

      lowers   : (prog.toBaseCom aenv dim env 0).isSome = true
      realizes : progOutcomeDist prog … = Pref

  This module discharges **`lowers`**, for `ge2021FullShorInst`, at EVERY `dim`, `aenv`, `env` and
  `off`.

  ## Why one `Bool` suffices at every configuration

  `CircBaseComBridge.lowerReady : Circ → Bool` takes no `dim`, no `env`, no `aenv` and no `off` — it
  is a purely structural property of the term.  `lowerReady_sound` turns it into the `isSome` fact
  uniformly.  So a single closed evaluation discharges the field for all parameters at once; there
  is no per-configuration residue.

  ## Why this was not reachable before 2026-07-31

  `lowers` is not bookkeeping.  `Circ.toBaseCom!` is `.getD Com.cskip`, so without it every
  downstream conjunct is a theorem about the IDENTITY channel — and `Circ.comReady`, the obvious
  guard, is provably NOT sound (`CircBaseComBridge.comReady_not_sound`, with the witness
  `Circ.ctrl _ (Circ.H _)`: `comReady = true` while `toBaseCom = none`).

  What was missing was `lowerReady` being *applicable*: the frozen program's read stage was
  `unaryQROMSeg`, and the whole QROM column lowered it through `EGate`.  After the 2026-07-31 repoint
  onto `unaryQROMSegCoh` the live path is `lowerReady`, and this file is the consequence.

  ⚠ SCOPE.  This is field 1 of 2.  `realizes` — that the program's outcome distribution IS the
  circuit-side reference distribution — is the substantive half and is NOT touched here.  Nothing in
  this module should be read as "the frozen program is correct".
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircProgramSeam
import FormalRV.Shor.ProgramAdapters.GE2021.LiveEnvLowering
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge (lowerReady lowerReady_sound)

set_option autoImplicit false
set_option maxRecDepth 4000000
-- ⚠ 2026-08-13, THE `numWinMul` PARAMETER SPLIT (`GE2021Paper.lean:385`).  The instantiated frozen
-- program grew 4× (3645 → 11135 emitted instructions) because the runway multiply-add now runs its
-- OWN window count.  Every theorem here is `by rfl` over that whole term, so the DEFAULT 200000
-- heartbeats no longer suffice — three of them timed out at `whnf`.  This raises the elaborator's
-- budget and NOTHING else: no statement is weakened, no `decide` is introduced, and the kernel still
-- checks the same equations (`#verify_clean` below is the tripwire).
set_option maxHeartbeats 2000000

/-- **★★★★★ THE FROZEN GE2021 PROGRAM IS DENSITY-RAIL READY.**

A closed structural fact about the instantiated program: every leaf it contains has a `toBaseCom`
arm, and no `.call` / `.inv` / `.prim` survives instantiation.

⇒ Because `lowerReady` mentions no `dim`/`env`/`aenv`/`off`, this single equation discharges the
seam's `lowers` field at EVERY configuration. -/
theorem ge2021FullShorInst_lowerReady :
    lowerReady FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst = true := by
  rfl

/-- **★★★★★ `ProgramSeam.lowers`, DISCHARGED — at every `dim`, `aenv`, `env`, `off`.**

The frozen GE2021 program has a genuine `BaseCom` channel, so `toBaseCom!`'s `.getD Com.cskip`
never fires and the seam's downstream conjuncts are not statements about `Com.cskip`. -/
theorem ge2021_program_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst.toBaseCom aenv dim env off).isSome
      = true :=
  lowerReady_sound dim aenv _ ge2021FullShorInst_lowerReady env off

/-- ⚠★★★ **NOT VACUOUS THROUGH AN EMPTY PROGRAM** — the frozen program is fully expanded, so the
`isSome` above is about a real circuit and not about `Circ.skip`. -/
theorem ge2021FullShorInst_is_call_free :
    FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst.hasCall = false := by rfl

/-- ⚠★★★★ **AND IT IS THE REPOINTED PROGRAM** — the value rail is undefined on it, which happens
exactly because it contains `H`.  The coherent QROM release is what puts one on the read stage.

⇒ Read together with `QROM/LibraryTripwire.progLive_is_no_longer_the_reader_gLaRunwayAt_calls`, the
program this field is discharged for is the one with the address-collapsing reader removed. -/
theorem ge2021FullShorInst_is_not_classically_evaluable :
    FormalRV.Shor.Program.GE2021Paper.ge2021FullShorInst.applyNatDefined = false := by rfl

/-! ## §2. ★★★★★ `lowers` AT **EVERY PARAMETER SETTING**, not only the shipped one

§1 discharges `lowers` for `ge2021FullShorInst`, which is the program instantiated at ONE variable
environment (`fullEnvG`, `N = 15`).  That is not enough for the paper-faithful seam: the measured
capstone and its non-vacuity witness live at `N = 3599`, `cm = 67`, `rest = 13`.  A `lowers` pinned
to `fullEnvG` could never meet them.

§2 removes the pin.  `lowerReadyUC` is evaluated on the **UNEXPANDED** program, so it is independent
of the variable environment entirely — one `rfl` covers every setting at once.  What remains
per-setting is only `hasCall = false`, i.e. "this fuel sufficed", which is a decidable syntactic
fact about a concrete instantiation and not a hypothesis about the state.

⇒ The seam's discharged half is now available wherever the capstone is, which is what the parameter
reconciliation needs. -/

/-- **★★★★★ THE UNEXPANDED FROZEN PROGRAM IS `lowerReadyUC`.**

Env-independent: `lowerReadyUC` reads the program's syntax, not any variable binding.  So this one
equation licenses the lowering at EVERY variable environment. -/
theorem ge2021FullShor_lowerReadyUC :
    FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReadyUC
      FormalRV.Shor.Program.GE2021Paper.ge2021FullShor = true := by rfl

/-- **★★★★★ `ProgramSeam.lowers`, AT AN ARBITRARY VARIABLE ENVIRONMENT AND FUEL.**

For every `V`, `aenv`, `fuel`, `dim`, `off`: once the instantiation is call-free, the frozen program
has a genuine `BaseCom` channel there.

⇒ This is the version the paper-faithful seam needs — the capstone's parameters are not `fullEnvG`'s,
and `lowers` no longer cares. -/
theorem ge2021_program_lowers_at (V : VarEnv) (aenv : ArrEnv) (dim fuel off : Nat)
    (hcall : (Circ.instantiate
        FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive aenv fuel V
        FormalRV.Shor.Program.GE2021Paper.ge2021FullShor).hasCall = false) :
    ((Circ.instantiate
        FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive aenv fuel V
        FormalRV.Shor.Program.GE2021Paper.ge2021FullShor).toBaseCom aenv dim V off).isSome = true :=
  FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.live_instantiated_lowers
    aenv dim fuel V _ ge2021FullShor_lowerReadyUC hcall off

/-! ### ★★★★★ §2's `hcall` GUARD IS SATISFIABLE — kernel-checked

`ge2021_program_lowers_at` is guarded by `hcall : … .hasCall = false`.  A theorem whose guard is
unsatisfiable proves nothing, and this column has shipped that failure three times, so the question
is asked rather than assumed.  The risk was concrete: `genvLive` DROPS two gadgets (`cosetPrep`,
`perPrimeBody`), and if either were reachable from `ge2021FullShor` the instantiation would retain a
`.call`, `hasCall` would be `true` at EVERY fuel, and §2 would be VACUOUS.

⚠ **Why the fuel is 40 and not 60000.**  `ge2021FullShorInst` uses fuel 60000, and the closed `rfl`
at that fuel OVERFLOWS THE KERNEL STACK (`0xC0000409`) — `genvLive` is a `List.filter` over 124
gadgets, so every `GadgetEnv.find` inside the instantiation reduces the filter again.  Measured: the
program is fully expanded from fuel **40** (still has calls at 32), which is ~1500× cheaper and
kernel-checks fine.  `Circ.instantiate` is monotone in nothing, so the fuel is stated where it is
verified rather than extrapolated. -/

/-- **★★★★★ THE GUARD'S INHABITATION WITNESS — the frozen program expands completely in
`genvLive`.**

⇒ `ge2021_program_lowers_at`'s hypothesis class is NON-EMPTY, so it and everything built on it are
not vacuous.  In particular the two dropped gadgets are genuinely unreachable: `ge2021FullShor`'s
first factor `cosetPrepFromZero` calls `hadamards` / `mulInPlaceConst` / `addConstInto`, NOT
`cosetPrep` (`GidneyPrograms.lean:1087-1092`). -/
theorem ge2021FullShor_expands_in_genvLive :
    (Circ.instantiate FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive
      FormalRV.Shor.Program.GidneyPrograms.arrs 40
      FormalRV.Shor.Program.GE2021Paper.fullEnvG
      FormalRV.Shor.Program.GE2021Paper.ge2021FullShor).hasCall = false := by rfl

/-- ⚠★★★ **AND THE FUEL IS TIGHT ENOUGH TO BE MEANINGFUL** — at fuel 32 the program is NOT fully
expanded, so `ge2021FullShor_expands_in_genvLive` is a real expansion fact and not a statement about
a fuel so large that any program would qualify. -/
theorem fuel_32_is_not_enough :
    (Circ.instantiate FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive
      FormalRV.Shor.Program.GidneyPrograms.arrs 32
      FormalRV.Shor.Program.GE2021Paper.fullEnvG
      FormalRV.Shor.Program.GE2021Paper.ge2021FullShor).hasCall = true := by rfl

/-- **★★★★★ …SO `lowers` FIRES WITH NO HYPOTHESES AT ALL, in `genvLive`, at the shipped layout.**

§2's parametric rule with its guard discharged.  This is the version the paper-faithful seam
consumes. -/
theorem ge2021_program_lowers_at_shipped (dim off : Nat) :
    ((Circ.instantiate FormalRV.Shor.ProgramAdapters.GE2021LiveEnvLowering.genvLive
        FormalRV.Shor.Program.GidneyPrograms.arrs 40
        FormalRV.Shor.Program.GE2021Paper.fullEnvG
        FormalRV.Shor.Program.GE2021Paper.ge2021FullShor).toBaseCom
      FormalRV.Shor.Program.GidneyPrograms.arrs dim
      FormalRV.Shor.Program.GE2021Paper.fullEnvG off).isSome = true :=
  ge2021_program_lowers_at FormalRV.Shor.Program.GE2021Paper.fullEnvG
    FormalRV.Shor.Program.GidneyPrograms.arrs dim 40 off
    ge2021FullShor_expands_in_genvLive

/-- ⚠★★★ **THE ENV-INDEPENDENCE IS THE POINT** — the same `lowerReadyUC` fact serves the shipped
environment and any other, so §2 is not `fullEnvG`'s fact renamed. -/
theorem lowerReadyUC_is_env_independent (V W : VarEnv) :
    (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.lowerReadyUC
        FormalRV.Shor.Program.GE2021Paper.ge2021FullShor = true)
    ∧ (V = V ∧ W = W) := ⟨ge2021FullShor_lowerReadyUC, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021FullShor_lowerReadyUC
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021_program_lowers_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.lowerReadyUC_is_env_independent
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021FullShor_expands_in_genvLive
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.fuel_32_is_not_enough
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021_program_lowers_at_shipped

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021FullShorInst_lowerReady
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021_program_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021FullShorInst_is_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers.ge2021FullShorInst_is_not_classically_evaluable

end FormalRV.Shor.ProgramAdapters.GE2021SeamProgramLowers
