/-
  FormalRV.QParamSpecPPM.FromQppm
  ───────────────────────────────
  **`qppm_def name from "…/f.qppm"` — DECLARE A CONSTANT AS THE PARSE OF A FILE.**

  The QParamPPM analogue of `prog_def` (`QParamSpec/FromProg.lean:153`) and `qec_def`
  (`QEC/Surface/FromQec.lean`).  Without it a `.qppm` is a document; with it the Lean constant IS
  the file, and a theorem about the constant is a theorem about the text.

  ⚠ **`addAndCompile`, NOT `addDecl`** — `addDecl` installs for the KERNEL only, with no LCNF, and
  every downstream `#eval`/`#guard` then fails with *"Failed to find LCNF signature"*.  The `.prog`
  rail records that exact incident.

  ⚠ **THE STALENESS TRAP.**  Editing a `.qppm` changes nothing Lake tracks, so importers REPLAY.
  After editing one, make a CONTENT change to the `.lean` that reads it before believing any build
  result.  `Pins.lean` records a control run for this.
-/
import FormalRV.QParamSpecPPM.Spec
import FormalRV.QParamSpec.Core.SourceLoad
import Lean.Elab.Command

namespace FormalRV.QParamSpecPPM

open Lean Lean.Elab FormalRV.QParamPPM FormalRV.Descent.CoherentPPM
open FormalRV.Shor.Program.GateLang FormalRV.PPM.Prog

/-! ## Reflection instances — derived HERE, not by editing the shared types. -/
deriving instance Lean.ToExpr for PKind
deriving instance Lean.ToExpr for GExpr
deriving instance Lean.ToExpr for GPred
deriving instance Lean.ToExpr for FormalRV.Descent.GateS
deriving instance Lean.ToExpr for PFactorS
deriving instance Lean.ToExpr for RotSym
-- ⚠ needed once PPMSymN gained `call`, which carries a placement map (Phase L0).
deriving instance Lean.ToExpr for MapExpr
deriving instance Lean.ToExpr for PPMSymN

/-- `qppm_def name from "FormalRV/QParamSpecPPM/QParamPPM/20_ZZmerge.qppm"` — declare
`name : PPMSymN` AS THE PARSE of that file. -/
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
              type        := mkConst ``PPMSymN
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpecPPM
