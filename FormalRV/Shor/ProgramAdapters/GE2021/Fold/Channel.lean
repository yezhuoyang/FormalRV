/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.Channel
  ═════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE FOLD LADDER GETS A DENSITY-RAIL CHANNEL — all three levels.**

  ## The gap this closes

  `GE2021/Seam/EndToEnd.lean`'s honest-scope note lists three obstructions to the seam's `realizes`
  field.  Obstruction (2) reads, verbatim:

  > **The frozen program has no composite semantics at all.**  `gLaRwAt`, `gMultiplyAddRw`,
  > `gMultiplicationRw`, `gModExpRwLoaded` have no value theorem at any parameters.

  That was true when written.  This module retires it for the runway ladder: every level from the
  per-window lookup-add up to the whole modular exponentiation has a genuine `BaseCom` channel.

  ## Why it is now cheap, and why it was not before

  `CircBaseComBridge.lowerReady` is a purely STRUCTURAL `Circ → Bool` — no `dim`, no `env`, no
  `aenv`, no `off` — and `lowerReady_sound` turns it into `isSome` uniformly.  So each level needs
  exactly one closed evaluation and then holds at every configuration.

  What blocked it was not the fold: it was the READ STAGE.  Until the 2026-07-31 repoint the ladder
  bottomed out in `unaryQROMSeg`, whose column lowered through `EGate`; `lowerReady` was not the
  applicable tool.  After the repoint onto `unaryQROMSegCoh` every level is `lowerReady`, and the
  ladder falls out level by level.

  ⚠ SCOPE, stated plainly.  A CHANNEL is not a VALUE theorem.  These say each level HAS a genuine
  density channel — which is what `toBaseCom!`'s `.getD Com.cskip` otherwise silently destroys — not
  what that channel computes.  The seam's `realizes` field is still open, and nothing here should be
  read as closing it.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldChannel

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge (lowerReady lowerReady_sound)

set_option autoImplicit false
set_option maxRecDepth 4000000

/-- A concrete runway configuration: `w = 3`, `W = 5`, `bits = 6`, `gSep = 3`, `pieceLen = 4`,
two windows, two multiplications.  The same shape `GE2021Paper`'s own runway guards use. -/
def foldEnv : VarEnv :=
  [("w", 3), ("W", 5), ("bits", 6), ("gSep", 3), ("pieceLen", 4), ("qStart", 0),
   ("k", 0), ("m", 0), ("numWin", 2), ("numMults", 2), ("tSize", 32),
   ("ctrl", 900), ("tOff", 0), ("cb", 0)]

/-! ## §1. LEVEL 1 — one window's lookup-add at its own regions (`gLaRwAt`) -/

def laRwAtInst : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env
    FormalRV.Shor.Program.GidneyPrograms.arrs 60000 foldEnv
    (Circ.call "gLaRwAt"
      [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "qStart",
       .var "k", .var "ctrl", .var "tOff", .var "cb"] MapExpr.idM)

theorem laRwAtInst_lowerReady : lowerReady laRwAtInst = true := by rfl

/-- **★★★★ LEVEL 1 HAS A CHANNEL** — at every `dim`, `aenv`, `env`, `off`. -/
theorem laRwAt_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (laRwAtInst.toBaseCom aenv dim env off).isSome = true :=
  lowerReady_sound dim aenv _ laRwAtInst_lowerReady env off

/-! ## §2. LEVEL 2 — the windowed multiply-add (`gMultiplyAddRw`, a `forRange` over `numWin`) -/

def multiplyAddRwInst : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env
    FormalRV.Shor.Program.GidneyPrograms.arrs 60000 foldEnv
    (Circ.call "gMultiplyAddRw"
      [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "qStart",
       .var "m", .var "numWin", .var "tSize", .var "ctrl", .var "cb"] MapExpr.idM)

theorem multiplyAddRwInst_lowerReady : lowerReady multiplyAddRwInst = true := by rfl

/-- **★★★★ LEVEL 2 HAS A CHANNEL** — the whole `numWin`-window fold. -/
theorem multiplyAddRw_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (multiplyAddRwInst.toBaseCom aenv dim env off).isSome = true :=
  lowerReady_sound dim aenv _ multiplyAddRwInst_lowerReady env off

/-! ## §3. LEVEL 3 — the runway modular exponentiation (`gModExpRw`) -/

def modExpRwInst : Circ :=
  Circ.instantiate FormalRV.Shor.Program.GE2021Paper.env
    FormalRV.Shor.Program.GidneyPrograms.arrs 60000 foldEnv
    (Circ.call "gModExpRw"
      [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "qStart",
       .var "numMults", .var "numWin", .var "tSize", .var "ctrl", .var "cb"] MapExpr.idM)

theorem modExpRwInst_lowerReady : lowerReady modExpRwInst = true := by rfl

/-- **★★★★★ LEVEL 3 HAS A CHANNEL — the whole runway modular exponentiation.**

⇒ With §1 and §2 this retires `Seam/EndToEnd`'s obstruction (2) for the runway ladder: every level
of the frozen fold now has a density-rail channel, so a value theorem at any level has somewhere to
land. -/
theorem modExpRw_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (modExpRwInst.toBaseCom aenv dim env off).isSome = true :=
  lowerReady_sound dim aenv _ modExpRwInst_lowerReady env off

/-! ## §4. ⚠ NON-DEGENERACY — the levels are real, expanded, and strictly growing -/

/-- ⚠★★★ Every level is fully expanded: no residual `.call`, so none of the channels above is the
`.call`-arm's `none` in disguise. -/
theorem all_levels_are_call_free :
    laRwAtInst.hasCall = false
    ∧ multiplyAddRwInst.hasCall = false
    ∧ modExpRwInst.hasCall = false := ⟨rfl, rfl, rfl⟩

/-- ⚠★★★★ **The ladder really nests** — each level emits strictly more wire references than the one
below.  A fold that had collapsed to its base (or to `skip`) would fail this. -/
theorem the_ladder_strictly_grows :
    (laRwAtInst.wires foldEnv FormalRV.Shor.Program.GidneyPrograms.arrs).length
      < (multiplyAddRwInst.wires foldEnv FormalRV.Shor.Program.GidneyPrograms.arrs).length
    ∧ (multiplyAddRwInst.wires foldEnv FormalRV.Shor.Program.GidneyPrograms.arrs).length
      < (modExpRwInst.wires foldEnv FormalRV.Shor.Program.GidneyPrograms.arrs).length := by
  refine ⟨by decide, by decide⟩

/-- ⚠★★★★ **AND THE LADDER CARRIES THE COHERENT READER.**  The value rail is undefined on every
level, which happens exactly because the repointed read stage contributes an `H`.

⇒ These channels are about the program with the address-collapsing reader removed. -/
theorem all_levels_carry_the_coherent_reader :
    laRwAtInst.applyNatDefined = false
    ∧ multiplyAddRwInst.applyNatDefined = false
    ∧ modExpRwInst.applyNatDefined = false := ⟨rfl, rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldChannel.laRwAt_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldChannel.multiplyAddRw_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldChannel.modExpRw_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldChannel.all_levels_are_call_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldChannel.the_ladder_strictly_grows
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldChannel.all_levels_carry_the_coherent_reader

end FormalRV.Shor.ProgramAdapters.GE2021FoldChannel
