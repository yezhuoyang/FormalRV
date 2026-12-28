import FormalRV.QParamSpec.QParam.QParamParser
import FormalRV.QParamSpec.Core.SourceLoad

/-!
# The `qparmspec_def` commands: spec obligations as parses of `.prog` files

This module defines the commands `qparmspec_def` and `qparmspec_defs` (`elabQParamDef`,
`elabQParamDefs`), which read a `.prog` file at elaboration time and declare a Lean constant equal
to the parse of one of its spec blocks (`blockOf`) or of its `define` table (`defenvOf`). It follows
the mechanism of `prog_def` in `FormalRV/QParamSpec/FromProg.lean`, so that a lane proves against
the parsed obligation rather than a Lean restatement.

This is layer 5 of the spec language, the consumer that makes the parser of layers 1 to 4
load-bearing: proof obligations are not written in Lean but parsed from `.prog` files. The mechanism
is the same three steps as `prog_def` and `spec_def`: read the file at elaboration time, parse it,
reflect the result with `ToExpr` and install a constant with `addAndCompile` (not `addDecl`, which
installs it for the kernel only, without compiled code). The trust boundary is therefore the same:
the parser and the `ToExpr` reflection, nothing else.

## Known limitation

Two parsers and two spec types are live at once: `FormalRV/QParamSpec/Parser.lean` reads the program
dialect (`·`, ` mod `, `<=`) into `GExpr`/`SProp`, while this reads the spec grammar (`*`, `%`, `≤`)
into `SExpr`/`SProp'`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab

namespace FormalRV.QParamSpec.QParamSpec.FromProg

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Parser

/-- Read a `QParamSpec` file and return the named spec block, or a diagnostic naming the blocks the
    file does declare — a missing unit is otherwise reported as a bare failure and sends the
    reader hunting in the wrong file. -/
def blockOf (src : String) (unit : String) : Except String SpecBlock := do
  let f ← parseSpecFile src
  match f.specs.find? (fun s => s.unit == unit) with
  | some b => return b
  | none =>
      throw s!"no `spec {unit}:` block (this file declares: {f.specs.map (·.unit)})"

/-- **The file's `define` table.**  Same parse, same file, the other half of the pair. -/
def defenvOf (src : String) : Except String DefEnv := do
  let f ← parseSpecFile src
  return f.defenv

/-- `qparmspec_def name from "FormalRV/Examples/Shor/Shor.prog" for "shor"` — declare
    `name : SpecBlock` as the parse of that file's `spec shor:` block.

    The whole block, not just `requires`: `assumes`, `ensures`, `outcomes` and `resource` are
    the S, A and R columns, and the law is that all of them are parsed.  `spec_def` could only
    ever emit `requires`, because those four lines were refused by the shipped parser. -/
syntax (name := specTemDef) "qparmspec_def " ident " from " str " for " str : command

open Lean.Elab.Command in
@[command_elab specTemDef]
def elabQParamDef : CommandElab := fun stx => do
  match stx with
  | `(qparmspec_def $nm:ident from $path:str for $u:str) => do
      let p := path.getString
      let unitName := u.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match blockOf src unitName with
      | .error e => throwError s!"qparmspec_def: {p} REFUSED — {e}"
      | .ok b =>
          let val := toExpr b
          liftTermElabM do
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``SpecBlock
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

/-! ## §2 `qparmspec_defs` — the `define` table, as A Lean constant

Without this command every user-declared function in a `.prog` file evaluates to `0`.
`SExpr.evalF` takes a `DefEnv` and its `.app` arm is `| none => 0` (`QParamExpr.lean`);
`parseAtom` emits `.app f ps` for any name, declared or not (`QParamParser.lean`).  So against
`de := []` a `.prog` line reading `outcomes Pr[ c[0,n) = s ] = groverProb(n,k)` would parse
cleanly and mean `Pr[…] = 0`, with no error and no warning.

The pairing is the risk this command creates: a consumer that writes
`specOutcomes groverReq lookupDefs …` is reading one file's line against another file's functions,
and nothing here can prevent that.  `FormalRV/QParamSpec/QParam/QParamBinding.lean` §0c pins each
lane's `DefEnv` to a distinguishing member of its own file with a `rfl` control, so a mismatch
fails the build. -/

/-- `qparmspec_defs groverDefs from "FormalRV/Examples/Grover/GroverLegacy.prog"` — declare
    `groverDefs : DefEnv` as the folded `define` table of that file.  Same reader, same file, same
    trust boundary as `qparmspec_def`; what is trusted is the parser and the `ToExpr` reflection,
    and nothing else. -/
syntax (name := specTemDefs) "qparmspec_defs " ident " from " str : command

open Lean.Elab.Command in
@[command_elab specTemDefs]
def elabQParamDefs : CommandElab := fun stx => do
  match stx with
  | `(qparmspec_defs $nm:ident from $path:str) => do
      let p := path.getString
      let src ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg p)
      match defenvOf src with
      | .error e => throwError s!"qparmspec_defs: {p} REFUSED — {e}"
      | .ok de =>
          let val := toExpr de
          liftTermElabM do
            Lean.addAndCompile (.defnDecl {
              name        := (← getCurrNamespace) ++ nm.getId
              levelParams := []
              type        := mkConst ``DefEnv
              value       := val
              hints       := .abbrev
              safety      := .safe })
  | _ => throwUnsupportedSyntax

end FormalRV.QParamSpec.QParamSpec.FromProg
