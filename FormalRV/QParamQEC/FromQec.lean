import FormalRV.QParamQEC.ParserProgram
import Lean.Elab.Command
import FormalRV.Core.Symbolic.ToExpr

/-!
# The `qec_def` command: a constant defined as the parse of a `.qec` file

This module defines the command `qec_def name from "…/f.qec"` (`elabQecDef`), which declares a constant
whose value is the parse of the file, so that the file and the Lean object cannot drift. It follows
`prog_def` and installs the declaration with `addAndCompile`, so that downstream `#eval` and `#guard`
work, with reflection instances for the parsed body `QecBody`. Editing a `.qec` file changes nothing Lake
tracks, so the reading module must change before a rebuild is believed.
-/

namespace FormalRV.QParamQEC

open Lean Lean.Elab FormalRV.QEC.Parametric FormalRV.QEC.Kernel

/-! ## Reflection instances.

Derived here, not by editing `QEC/Parametric/Syntax.lean`.  `QecStmtS` has 21 users including
the CainXu headline theorems; adding a `deriving` clause there would pull `Lean` into a type at the
bottom of that stack for no reason.  An instance may live anywhere, so it lives with the command
that needs it. -/
deriving instance Lean.ToExpr for FormalRV.PPM.Prog.PKind
-- `IdxExpr` is the one carrier; its `ToExpr` is derived once in `Core/Symbolic/ToExpr.lean`.
deriving instance Lean.ToExpr for LogicalOp
deriving instance Lean.ToExpr for QecStmtS
deriving instance Lean.ToExpr for LFactor
deriving instance Lean.ToExpr for RegionE
-- §1b's surface fields.  `qec_def` turns a parsed file into a Lean constant, so every type a
--   statement now carries needs a `ToExpr` — otherwise the binding silently could not be built.
deriving instance Lean.ToExpr for Band
deriving instance Lean.ToExpr for SAddr
deriving instance Lean.ToExpr for MergedBlk
deriving instance Lean.ToExpr for ExtractSite
deriving instance Lean.ToExpr for SplitSite
deriving instance Lean.ToExpr for MagicKind
deriving instance Lean.ToExpr for QECStmt

/-- The statements of a parsed `.qec` file. -/
abbrev QecBody := List QECStmt

/-- `qec_def name from "FormalRV/QParamQEC/programs/cnot.qec"` — declare `name : QecBody` as the
parse of that file.  A parse error, or a missing file, is an elaboration error. -/
syntax (name := qecDef) "qec_def " ident " from " str : command

open Lean.Elab.Command in
@[command_elab qecDef]
def elabQecDef : CommandElab := fun stx => do
  match stx with
  | `(qec_def $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO)
        (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match Parser.parseProgram src with
      | .error e => throwError s!"qec_def: {p} REFUSED — {e}"
      | .ok (_, stmts, _, _) =>
          let val := toExpr stmts
          liftTermElabM do
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``QecBody
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

end FormalRV.QParamQEC
