/-
  FormalRV.QEC.Surface.FromQec
  ────────────────────────────
  **`qec_def name from "…/f.qec"` — DECLARE A CONSTANT AS THE PARSE OF A FILE.**

  ## Why this command exists at all

  A hand-written Lean term that merely *resembles* the source file is the defect this repository
  keeps re-finding: the obligation must **BE** the parse, or the file and the proof drift and
  nothing detects it.  `StatementsPins` built its examples by hand; this command makes the file
  the definiens instead.

  Same shape as the logical layer's `prog_def` (`QParamSpec/FromProg.lean:153`), including its
  hard-won detail:

  ⚠ **`addAndCompile`, NOT `addDecl`.**  `addDecl` installs for the KERNEL only, with no compiler
  (LCNF) code, and every downstream `#eval`/`#guard` then fails with *"Failed to find LCNF
  signature"* and drags consumers into `noncomputable`.

  ⚠ **THE STALENESS TRAP.**  Editing a `.qec` changes nothing Lake tracks, so importers REPLAY.
  After editing a `.qec`, make a CONTENT change to the `.lean` that reads it before believing any
  build result.  A negative control for this is the only way to know the binding is live —
  `FromQecPins` carries one.
-/
import FormalRV.QEC.Surface.ParserProgram
import Lean.Elab.Command

namespace FormalRV.QEC.Surface

open Lean Lean.Elab FormalRV.QEC.Parametric FormalRV.QEC.Kernel

/-! ## Reflection instances.

⚠ Derived HERE, not by editing `QEC/Parametric/Syntax.lean`.  `QecStmtS` has 21 users including
the CainXu headline theorems; adding a `deriving` clause there would pull `Lean` into a type at the
bottom of that stack for no reason.  An instance may live anywhere, so it lives with the command
that needs it. -/
deriving instance Lean.ToExpr for FormalRV.PPM.Prog.PKind
deriving instance Lean.ToExpr for IdxExpr
deriving instance Lean.ToExpr for LogicalOp
deriving instance Lean.ToExpr for QecStmtS
deriving instance Lean.ToExpr for LFactor
deriving instance Lean.ToExpr for RegionE
deriving instance Lean.ToExpr for MagicKind
deriving instance Lean.ToExpr for KStmt

/-- The statements of a parsed `.qec` file. -/
abbrev QecBody := List KStmt

/-- `qec_def name from "FormalRV/QEC/Surface/programs/cnot.qec"` — declare `name : QecBody` AS THE
PARSE of that file.  A parse error, or a missing file, is an elaboration error. -/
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

end FormalRV.QEC.Surface
