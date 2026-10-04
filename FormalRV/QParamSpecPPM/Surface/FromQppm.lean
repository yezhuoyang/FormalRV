/-
  FormalRV.QParamSpecPPM.FromQppm
  ───────────────────────────────
  **`qppm_def name from "…/f.qppm"` — DECLARE A CONSTANT AS THE PARSE OF A FILE.**

  The QParamPPM analogue of `prog_def` (`QParamSpec/FromProg.lean:153`) and `qec_def`
  (`QParamQEC/FromQec.lean`).  Without it a `.qppm` is a document; with it the Lean constant IS
  the file, and a theorem about the constant is a theorem about the text.

  ⚠ **`addAndCompile`, NOT `addDecl`** — `addDecl` installs for the KERNEL only, with no LCNF, and
  every downstream `#eval`/`#guard` then fails with *"Failed to find LCNF signature"*.  The `.prog`
  rail records that exact incident.

  ⚠ **THE STALENESS TRAP.**  Editing a `.qppm` changes nothing Lake tracks, so importers REPLAY.
  After editing one, make a CONTENT change to the `.lean` that reads it before believing any build
  result.  `Pins.lean` records a control run for this.
-/
import FormalRV.QParamSpecPPM.Surface.Spec
import FormalRV.QParamSpec.Core.SourceLoad
import Lean.Elab.Command
import FormalRV.Core.Symbolic.ToExpr

namespace FormalRV.QParamSpecPPM

open Lean Lean.Elab FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang FormalRV.PPM.Prog

/-! ## Reflection instances — derived HERE, not by editing the shared types. -/
deriving instance Lean.ToExpr for FormalRV.QParamPPM.MagicSpecies
deriving instance Lean.ToExpr for PKind
-- ★ the register now rides on the SITE, so it must reflect too
deriving instance Lean.ToExpr for FormalRV.QParamPPM.PReg
-- `GExpr` is the one carrier; its `ToExpr` is derived once in `Core/Symbolic/ToExpr.lean`.
-- ⚠ AFTER `GExpr`: `CSite` mentions it, and a deriving handler needs its argument's instance first
deriving instance Lean.ToExpr for FormalRV.QParamPPM.CReg
deriving instance Lean.ToExpr for FormalRV.QParamPPM.CSite
deriving instance Lean.ToExpr for GPred
deriving instance Lean.ToExpr for FormalRV.Descent.GateS
deriving instance Lean.ToExpr for PFactorS
deriving instance Lean.ToExpr for RotSym
-- ⚠ needed once QParamPPMAST gained `call`, which carries a placement map (Phase L0).
deriving instance Lean.ToExpr for MapExpr
deriving instance Lean.ToExpr for QParamPPMAST
-- ⚠ needed by `qppm_file_def` below, which binds the WHOLE file rather than just its body.
deriving instance Lean.ToExpr for PPMGadget
deriving instance Lean.ToExpr for QppmFile

/-- `qppm_def name from "FormalRV/Examples/QParamPPM/ZZmerge.qppm"` — declare
`name : QParamPPMAST` AS THE PARSE of that file. -/
syntax (name := qppmDef) "qppm_def " ident " from " str : command

open Lean.Elab.Command in
@[command_elab qppmDef]
def elabQppmDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_def $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Parser.parseFile src with
      | .error e => throwError s!"qppm_def: {p} REFUSED — {e}"
      | .ok f =>
          let val := toExpr f.prog
          liftTermElabM do
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``QParamPPMAST
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

/-- `qppm_file_def name from "…/f.qppm"` — declare `name : QppmFile` as the parse of the WHOLE
file: its `params`, its `gadget` blocks, its widths, AND its `spec` block's `resource` line.

⚠⚠ **WHY THIS EXISTS: `qppm_def` ABOVE BINDS ONLY `f.prog`.**  Everything else the reader parsed
was discarded at `toExpr f.prog`, with two consequences that defeated the point of a source-bound
corpus:

  * a file's `gadget` blocks did not survive the binding, so a caller had to rebuild the
    `QppmFile` by hand — and `Pins.lean`'s `zzBare := { prog := zzMerge }` does exactly that,
    silently supplying `gadgets := []`;
  * the `resource` line `specPPMCostOK` checks was HAND-TRANSCRIBED into Lean beside the constant
    (`zzSpec`'s literal `[("meas","1"), …]`).  A hand-written obligation is not the file's
    obligation: change the `.qppm`'s `resource` line and nothing notices.  ★ The rule this breaks
    is the one the corpus exists to enforce — THE OBLIGATION MUST *BE* THE PARSE.

`qppm_def` is kept: a theorem pinning a program's SHAPE wants the bare `QParamPPMAST`. -/
syntax (name := qppmFileDef) "qppm_file_def " ident " from " str : command

open Lean.Elab.Command in
@[command_elab qppmFileDef]
def elabQppmFileDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_file_def $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Parser.parseFile src with
      | .error e => throwError s!"qppm_file_def: {p} REFUSED — {e}"
      | .ok f =>
          let val := toExpr f
          liftTermElabM do
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``QppmFile
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpecPPM
