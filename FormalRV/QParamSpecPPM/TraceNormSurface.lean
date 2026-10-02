import FormalRV.QParamSpecPPM.SpecParse
import FormalRV.QParamSpec.Core.ProgramSource

/-!
# `within ||Tr_anc(.)||_1 <= E`: the trace-norm bound of a QParamSpecPPM row

A row compiled through the verified pass chain (`FormalRV/Descent/Passes`) states its error as

    ensures   A  within ||Tr_anc(.)||_1 <= E
    outcomes  Pr[ P ] ≥ q - E

Its meaning is `Descent/Passes/TraceNormSpec.lean`'s `TraceNormRow`.  From every valid input meeting
`assumes`, with the fresh resources clean, the output `ρ'` has a state `σ` meeting `A` with
`‖Tr_anc (ρ' − σ)‖₁ ≤ E`: the trace norm of the difference after tracing out `anc`, the ancilla
sites and records the program allocates beyond its declared `q` and `c` registers.  The outcome
bound is an ordinary `outcomes` clause, already relaxed by `E`, and holds of `ρ'` itself.

This is not the operator-norm reading of `within ||.||` (`ApproximateSpec.approxAssertionHolds`),
which compares whole states, junk on fresh resources included, and which the chain does not prove.

This module is the reader.  It removes the one suffix from the one `ensures` clause, parses `E`, and
reads the rest of the row with `SpecParse` unchanged: the same clauses, `define` table and
compilation checks.  The strict reader `SpecParse` refuses the suffix (the assertion does not close
on `}}`), so no consumer of that reader can take such a row for an exact one.

`qppm_tracenorm_def` makes the parse of an artifact's row a Lean constant, with the trust boundary
of `qppm_compilation_def`: the parser and the `ToExpr` reflection.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Parser

namespace FormalRV.QParamSpecPPM.TraceNormSurface

def marker : String := "within ||Tr_anc(.)||_1 <="

/-- Remove the `within ||Tr_anc(.)||_1 <= E` suffix from a row's lines: the remaining logical lines
and the parsed bound, if there was one.  The suffix is refused off the `ensures` clause, twice,
empty, unparsable, or beside a `within ||.||` bound — one row states one norm. -/
def cut (pc : PCtx) (lines : List String) : Except String (List String × Option SExpr) := do
  let joined := logicalLines (specKeywords ++ ["∀", "∃", "verify"]) lines
  let mut out : List String := []
  let mut bound : Option SExpr := none
  for line in joined do
    let t := line.trimAscii.toString
    if (t.splitOn "within ||Tr_anc").length > 1 then
      let (_, rest) ← peelBinders pc t
      if !rest.trimAscii.toString.startsWith "ensures" then
        throw "a trace-norm bound is outside the ensures clause"
      if bound.isSome then throw "duplicate trace-norm bound"
      match t.splitOn marker with
      | [before, after] =>
          let text := after.trimAscii.toString
          if text.isEmpty then throw "empty trace-norm bound"
          bound := some (← parseExpr pc (SpecParse.normOps text))
          out := out ++ [before.trimAsciiEnd.toString]
      | _ => throw "expected one `within ||Tr_anc(.)||_1 <= E` suffix"
    else out := out ++ [line]
  if bound.isSome && joined.any (fun l ↦ (l.splitOn "within ||.||").length > 1) then
    throw "a row states one norm: `within ||Tr_anc(.)||_1` beside `within ||.||`"
  return (out, bound)

/-- A row read with its trace-norm bound. -/
structure Row where
  block : SpecBlock
  defs : DefEnv
  checks : List CompilationChecks.Check
  probability : Option SExpr
  traceNorm : Option SExpr

/-- ★ **The artifact's `spec <unit>:` row, with its trace-norm bound.**  The program row takes its
record base from the `program[q: …]` header, as `BoundContract` does. -/
def rowOf (src : String) (f : QppmFile) (unit : String) : Except String Row := do
  let pc ← SpecParse.pctxOf f
  let [(_, lines)] := f.specs.filter (fun s ↦ s.1 == unit)
    | throw s!"expected exactly one `spec {unit}:` block"
  let (rest, traceNorm) ← cut pc lines
  let f' := { f with specs := f.specs.map (fun s ↦ if s.1 == unit then (s.1, rest) else s) }
  let (b, de, checks, probability) ← SpecParse.checkedBlockWithOutcomeOf f' unit
  if b.ensures.any (fun a ↦ a.err.isSome) then
    throw "the row carries an operator-norm bound; `SpecParse` reads it"
  let b ← if unit == "program" then do
      let some width := parseQWidth pc unit (src.splitOn "\n")
        | throw "cannot read the program's record base from its `q:` header"
      pure { b with qWidth := some width }
    else pure b
  return ⟨b, de, checks, probability, traceNorm⟩

def rowOfFile (path unit : String) : IO Row := do
  let src ← FormalRV.ProgramSource.readText path
  let f ← match FormalRV.QParamPPM.Parser.parseFile src with
    | .error e => throw <| IO.userError s!"{path}: {e}"
    | .ok f => pure f
  match rowOf src f unit with
  | .error e => throw <| IO.userError s!"{path}: spec {unit}: {e}"
  | .ok r => return r

/-- `qppm_tracenorm_def row from "…qppm" for "program"` declares `row : SpecBlock`, `row_defs`,
`row_checks`, `row_outcomeError` (a `within probability` bound, if any) and `row_traceNormError`
(the `within ||Tr_anc(.)||_1` bound) as the parse of that artifact's row. -/
syntax (name := qppmTraceNormDef) "qppm_tracenorm_def " ident " from " str " for " str : command

open Lean.Elab.Command in
@[command_elab qppmTraceNormDef]
def elabQppmTraceNormDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_tracenorm_def $nm:ident from $path:str for $u:str) => do
      let r ← liftM (m := IO) (rowOfFile path.getString u.getString)
      liftTermElabM do
        let name := (← getCurrNamespace) ++ nm.getId
        let optE := mkApp (mkConst ``Option [0]) (mkConst ``SExpr)
        Lean.addAndCompile (.defnDecl {
          name, levelParams := [], type := mkConst ``SpecBlock, value := toExpr r.block,
          hints := .abbrev, safety := .safe })
        Lean.addAndCompile (.defnDecl {
          name := name.appendAfter "_defs", levelParams := [], type := mkConst ``DefEnv,
          value := toExpr r.defs, hints := .abbrev, safety := .safe })
        Lean.addAndCompile (.defnDecl {
          name := name.appendAfter "_checks", levelParams := [],
          type := mkApp (mkConst ``List [0]) (mkConst ``CompilationChecks.Check),
          value := toExpr r.checks, hints := .abbrev, safety := .safe })
        Lean.addAndCompile (.defnDecl {
          name := name.appendAfter "_outcomeError", levelParams := [], type := optE,
          value := toExpr r.probability, hints := .abbrev, safety := .safe })
        Lean.addAndCompile (.defnDecl {
          name := name.appendAfter "_traceNormError", levelParams := [], type := optE,
          value := toExpr r.traceNorm, hints := .abbrev, safety := .safe })
  | _ => throwUnsupportedSyntax

private def row : List String :=
  ["  requires  0 < n", "  assumes   {{ |0⟩_q[0, n) }}",
   "  ensures   {{ |0⟩_q[0, n) }}  within ||Tr_anc(.)||_1 <= (Σ i < n . 3·synthEps[n//2+i])",
   "  outcomes  Pr[ c[0, 1) = 0 ] ≥ 1/2 - (Σ i < n . 3·synthEps[n//2+i])"]

-- The bound is read, `//` as floor division, and the clause keeps its assertion.
#guard match cut {} row with
  | .ok (ls, some (.sum "i" (.var "n")
      (.mul (.lit 3) (.idx "synthEps" (.add (.fdiv (.var "n") (.lit 2)) (.var "i")))))) =>
      ls.any (· == "ensures   {{ |0⟩_q[0, n) }}")
  | _ => false
-- The rest of the row, the relaxed outcome bound included, is an ordinary row.
#guard (parseSpecBlock {} "u" (SpecParse.semanticLines (match cut {} row with
  | .ok (ls, _) => ls | .error _ => [])).1).isOk
-- The strict reader refuses the uncut row: it cannot mistake it for an exact one.
#guard !(parseSpecBlock {} "u" (SpecParse.semanticLines row).1).isOk
-- Refusals.
#guard !(cut {} ["  assumes {{ |0⟩_q[0] }}  within ||Tr_anc(.)||_1 <= e",
  "  ensures {{ |0⟩_q[0] }}"]).isOk
#guard !(cut {} ["  ensures {{ |0⟩_q[0] }}  within ||Tr_anc(.)||_1 <= e within ||Tr_anc(.)||_1 <= e"]).isOk
#guard !(cut {} ["  ensures {{ |0⟩_q[0] }}  within ||Tr_anc(.)||_1 <="]).isOk
#guard !(cut {} ["  ensures {{ |0⟩_q[0] }}  within ||Tr_anc(.)||_1 <= (e"]).isOk
#guard !(cut {} ["  ensures {{ |0⟩_q[0] }}  within ||Tr_anc(.)||_1 <= e",
  "  outcomes none  within ||.|| <= e"]).isOk
-- A row with no suffix passes through unchanged.
#guard match cut {} ["  ensures {{ |0⟩_q[0] }}"] with
  | .ok (["ensures {{ |0⟩_q[0] }}"], none) => true
  | _ => false

end FormalRV.QParamSpecPPM.TraceNormSurface
