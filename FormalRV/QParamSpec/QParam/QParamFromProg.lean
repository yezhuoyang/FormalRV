/-
  FormalRV.QParamSpec.QParamFromProg — **`qparmspec_def` — THE OBLIGATION, AS A LEAN CONSTANT.**

  Layer 5, and the one that makes the other four load-bearing.

  ## WHY THIS FILE DECIDES WHETHER ANY OF IT IS REAL

  Owner, 2026-08-20: *"You cannot define any proof obligation in Lean.  All proof obligations are
  parsed from `QParamSpec/*.prog`."*  Layers 1–4 can PARSE the corpus — 8/8 files, 110/110 spec
  blocks — but until a lane can WRITE DOWN the parse and prove against it, that is a parser with
  no consumer: green, and dead.  `a-green-module-can-be-dead-only-a-consumer-reveals-it` is the
  shape, and this command is the consumer.

  ## THE MECHANISM IS `FormalRV/QParamSpec/FromProg.lean`'s, DELIBERATELY

  `prog_def` / `spec_def` already do exactly this for the shipped `Exercise/programs/*.prog`:
  read the file at elaboration time, parse it, reflect the result with `ToExpr`, and
  `addAndCompile` a constant.  This is the same three steps against the QParamSpec grammar, so the
  trust boundary is the same one and is stated in the same place — what is trusted is the PARSER
  and the `ToExpr` reflection, and nothing else.

  ⚠ `addAndCompile`, not `addDecl`, for the same reason `FromProg` gives.

  ## ⚠ WHAT IS STILL TWO THINGS, AND MUST NOT STAY THAT WAY

  `FormalRV/QParamSpec/Parser.lean` reads the shipped corpus (`·`, ` mod `, `<=`) into `GExpr`/`SProp`;
  this reads `QParamSpec` (`*`, `%`, `≤`) into `SExpr`/`SProp'`.  Two parsers and two spec types are
  live at once, which is precisely the two-rail state the one-rail rule forbids.  It is tolerable
  ONLY as a migration in progress: the end state is that `SProp` is deleted and every
  `GadgetSpec` obligation field is a `qparmspec_def`.  Anyone reading this file mid-migration should
  treat that as owed work, not as a design.
-/
import FormalRV.QParamSpec.QParam.QParamParser
import FormalRV.QParamSpec.Core.SourceLoad

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab

namespace FormalRV.QParamSpec.QParamSpec.FromProg

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Parser

/-- Read a `QParamSpec` file and return the named spec block, or a diagnostic naming the blocks the
    file DOES declare — a missing unit is otherwise reported as a bare failure and sends the
    reader hunting in the wrong file. -/
def blockOf (src : String) (unit : String) : Except String SpecBlock := do
  let f ← parseSpecFile src
  match f.specs.find? (fun s => s.unit == unit) with
  | some b => return b
  | none =>
      throw s!"no `spec {unit}:` block (this file declares: {f.specs.map (·.unit)})"

/-- ★★★★★ **THE FILE'S `define` TABLE.**  Same parse, same file, the other half of the pair. -/
def defenvOf (src : String) : Except String DefEnv := do
  let f ← parseSpecFile src
  return f.defenv

/-- `qparmspec_def name from "FormalRV/QParamSpec/QParam/Shor.prog" for "shor"` — declare `name : SpecBlock` as the
    PARSE of that file's `spec shor:` block.

    ★ The whole block, not just `requires`: `assumes`, `ensures`, `outcomes` and `resource` are
    the S, A and R columns, and the law is that ALL of them are parsed.  `spec_def` could only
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

/-! ## §2 ★★★★★ `qparmspec_defs` — **THE `define` TABLE, AS A LEAN CONSTANT**

⚠⚠ **WITHOUT THIS COMMAND EVERY USER-DECLARED FUNCTION IN A `.prog` FILE EVALUATES TO `0`.**

`SExpr.evalF` takes a `DefEnv` and its `.app` arm is `| none => 0` (`QParamExpr.lean:439`);
`parseAtom` emits `.app f ps` for ANY name, declared or not (`QParamParser.lean:358`).  Until
2026-08-21 `parseSpecFile` computed the `DefEnv` and DISCARDED it, `qparmspec_def` reflected the
`SpecBlock` alone, and consequently all ~20 call sites passed `de := []`.  A `.prog` line reading
`outcomes Pr[ c[0,n) = s ] = groverProb(n,k)` therefore parsed cleanly and MEANT `Pr[…] = 0` —
a false claim wearing the corpus's words, with no error and no warning.

★ THE PAIRING IS THE RISK THIS COMMAND CREATES, so name it: a consumer that writes
`specOutcomes groverReq lookupDefs …` is reading one file's line against another file's functions.
Nothing here can prevent that. `FormalRV/QParamSpec/QParamBinding.lean` §0b carries a `rfl` control per
lane pinning each `DefEnv` to a distinguishing member of its own file, which is what makes a
mismatch go red rather than go unnoticed. -/

/-- `qparmspec_defs groverDefs from "FormalRV/Examples/Grover/GroverLegacy.prog"` — declare `groverDefs : DefEnv`
    as the folded `define` table of that file.  Same reader, same file, same trust boundary as
    `qparmspec_def`; what is trusted is the PARSER and the `ToExpr` reflection, and nothing else. -/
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
