import FormalRV.QParamSpecPPM.Surface.SpecParse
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

Two printed forms are read besides the plain row (row errors on every spec row, 2026-10-03):

* a record-conditioned row prints its `given` clause on the `ensures` line, before the bound,
  `ensures {{ B }} given c[…] = m  within ||Tr_anc(.)||_1 <= W`; `cut` returns it as the two clauses
  `ensures {{ B }}` and `given c[…] = m` (`splitGiven`), as the source writes them;
* a unit with no source spec prints `ensures unspecified within ||Tr_anc(.)||_1 <= W`: `rowOf` reads
  no assertion, the bound `W`, and `Row.unspecified`.

`rowOf` refuses a row whose bound or `given` clause mentions a `define` name the table does not
bind: each would denote `0` at `SExpr.evalF` (the clauses are checked by `SpecParse`).

**The located reader.**  Every gadget row states its own logical-error term `pL * NL_g(xs) + pT *
NT_g(xs) + pI * N_I`; the count functions `NL_g`, `NT_g` are declared in the artifact's `noise` block,
not as `define`s, so `rowOf` alone (the artifact's `define` table) refuses such a row.  `rowOfLoc`
reads a row in the artifact's whole definition table — its `define`s followed by the noise block's
count functions (`countDefines`) — and `qppm_locrow_def` makes that parse a constant.  A gadget row is
read without parsing the gadget bodies (`stripBodies`): a row's parse reads the file's `params`,
`amps`, `define` lines, noise block and `spec` blocks only.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Elab
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Parser

namespace FormalRV.QParamSpecPPM.TraceNormSurface

def marker : String := "within ||Tr_anc(.)||_1 <="

/-- `ensures {{ … }} given G` (the bound already cut) is the two clauses `ensures {{ … }}` and
`given G`, as the source writes them. -/
def splitGiven (l : String) : List String :=
  match l.splitOn "}} given " with
  | [a, b] => if a.trimAscii.toString.startsWith "ensures" then [a ++ "}}", "given " ++ b] else [l]
  | _ => [l]

/-- The line `ensures unspecified` (the bound already cut). -/
def isUnspecified (l : String) : Bool :=
  " ".intercalate ((l.trimAscii.toString.splitOn " ").filter (· ≠ "")) == "ensures unspecified"

/-- Remove the `within ||Tr_anc(.)||_1 <= E` suffix from a row's lines: the remaining logical lines
and the parsed bound, if there was one.  The suffix is refused off the `ensures` clause, twice,
empty, unparsable, or beside a `within ||.||` bound — one row states one norm.  A `given` clause
printed on the bound's `ensures` line is returned as its own line (`splitGiven`). -/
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
          out := out ++ splitGiven before.trimAsciiEnd.toString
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
  /-- The row reads `ensures unspecified within W`: no assertion, the bound only. -/
  unspecified : Bool

/-- The `define` names a bound and a `given` clause mention that a table does not bind. -/
def boundUnresolved (de : DefEnv) (bound : Option SExpr) (given : Option (Band × SExpr)) :
    List String :=
  let nb : SpecParse.Names := match bound with
    | some e => SpecParse.namesE e
    | none => {}
  let ng : SpecParse.Names := match given with
    | some g => SpecParse.namesBand g.1 ++ SpecParse.namesE g.2
    | none => {}
  ((nb ++ ng).apps.eraseDups).filter (fun x ↦ !(de.map Prod.fst).contains x)

/-- ★ **The artifact's `spec <unit>:` row, with its trace-norm bound.**  The program row takes its
record base from the `program[q: …]` header, as `BoundContract` does. -/
def rowOf (src : String) (f : QppmFile) (unit : String) : Except String Row := do
  let pc ← SpecParse.pctxOf f
  let [(_, lines)] := f.specs.filter (fun s ↦ s.1 == unit)
    | throw s!"expected exactly one `spec {unit}:` block"
  let (rest, traceNorm) ← cut pc lines
  let unspec := rest.filter isUnspecified
  let rest := rest.filter (!isUnspecified ·)
  if unspec.length > 1 then throw "more than one `ensures unspecified`"
  if unspec.length == 1 && traceNorm.isNone then throw "`ensures unspecified` with no bound"
  -- a unit with no source spec: the bound only (`SpecText.unspecRow`); `SpecParse` would refuse the
  -- block for its missing `requires`, so the row is built here, after the same checks
  if unspec.length == 1 && (SpecParse.semanticLines rest).1.isEmpty then
    let (de, _) ← SpecParse.envOf f
    let checks ← CompilationChecks.readComplete rest
    let bad := boundUnresolved de traceNorm none
    unless bad.isEmpty do
      throw s!"the bound mentions names this artifact cannot resolve — each would denote 0 at \
`SExpr.evalF`: defines {bad}"
    return ⟨⟨unit, [], .tt, none, none, .none, [], none, none⟩, de, checks, none, traceNorm, true⟩
  let f' := { f with specs := f.specs.map (fun s ↦ if s.1 == unit then (s.1, rest) else s) }
  let (b, de, checks, probability) ← SpecParse.checkedBlockWithOutcomeOf f' unit
  if b.ensures.any (fun a ↦ a.err.isSome) then
    throw "the row carries an operator-norm bound; `SpecParse` reads it"
  if unspec.length == 1 && b.ensures.isSome then
    throw "`ensures unspecified` beside an `ensures` assertion"
  let bad := boundUnresolved de traceNorm b.given
  unless bad.isEmpty do
    throw s!"the bound or `given` clause mentions names this artifact cannot resolve — each would \
denote 0 at `SExpr.evalF`: defines {bad}"
  let b ← if unit == "program" then do
      let some width := parseQWidth pc unit (src.splitOn "\n")
        | throw "cannot read the program's record base from its `q:` header"
      pure { b with qWidth := some width }
    else pure b
  return ⟨b, de, checks, probability, traceNorm, unspec.length == 1⟩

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

/-! ## The located reader -/

/-- The count-function lines of the `noise` block (`NL_g(xs) = …`, `NT_g(xs) = …`), as `define`
lines. -/
def countDefines (src : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut inNoise := false
  for raw in src.splitOn "\n" do
    let l := raw.replace "\r" ""
    if l.startsWith "noise" then inNoise := true; continue
    if inNoise && l.startsWith " " then
      let t := l.trimAscii.toString
      if t.startsWith "NL_" || t.startsWith "NT_" then out := out.push ("define " ++ t)
      continue
    inNoise := false
  return out.toList

/-- The text without its gadget bodies: every `gadget …:` header and the indented lines under it
are dropped. -/
def stripBodies (src : String) : String := Id.run do
  let mut out : Array String := #[]
  let mut skip := false
  for raw in src.splitOn "\n" do
    let l := raw.replace "\r" ""
    if l.startsWith "gadget " then skip := true; continue
    if skip && (l.startsWith " " || l.isEmpty) then continue
    skip := false
    out := out.push l
  return "\n".intercalate out.toList

/-- ★ **A row read in the artifact's whole definition table**: its `define`s, then the noise
block's count functions. -/
def rowOfLoc (src : String) (f : QppmFile) (unit : String) : Except String Row :=
  rowOf src { f with defines := f.defines ++ countDefines src } unit

/-- Read a row of a file: a gadget row from the text without bodies, the program row (it reads its
`program[q: …]` header), or a file whose text without bodies does not parse, from the whole text. -/
def rowOfFileLoc (path unit : String) : IO Row := do
  let full ← FormalRV.ProgramSource.readText path
  let stripped := stripBodies full
  let first : Except String QppmFile :=
    if unit == "program" then .error "program" else FormalRV.QParamPPM.Parser.parseFile stripped
  let (src, f) ← match first with
    | .ok f => pure (stripped, f)
    | .error _ => match FormalRV.QParamPPM.Parser.parseFile full with
      | .error e => throw <| IO.userError s!"{path}: {e}"
      | .ok f => pure (full, f)
  match rowOfLoc src f unit with
  | .error e => throw <| IO.userError s!"{path}: spec {unit}: {e}"
  | .ok r => return r

/-- `qppm_locrow_def row from "…qppm" for "g"` declares what `qppm_tracenorm_def` declares, the row
read in the artifact's `define`s followed by its count functions. -/
syntax (name := qppmLocRowDef) "qppm_locrow_def " ident " from " str " for " str : command

open Lean.Elab.Command in
@[command_elab qppmLocRowDef]
def elabQppmLocRowDef : CommandElab := fun stx => do
  match stx with
  | `(qppm_locrow_def $nm:ident from $path:str for $u:str) => do
      let r ← liftM (m := IO) (rowOfFileLoc path.getString u.getString)
      liftTermElabM do
        let name := (← getCurrNamespace) ++ nm.getId
        let optE := mkApp (mkConst ``Option [0]) (mkConst ``SExpr)
        let add (n : Name) (type value : Expr) : TermElabM Unit :=
          Lean.addAndCompile (.defnDecl {
            name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })
        add name (mkConst ``SpecBlock) (toExpr r.block)
        add (name.appendAfter "_defs") (mkConst ``DefEnv) (toExpr r.defs)
        add (name.appendAfter "_checks") (mkApp (mkConst ``List [0])
          (mkConst ``CompilationChecks.Check)) (toExpr r.checks)
        add (name.appendAfter "_outcomeError") optE (toExpr r.probability)
        add (name.appendAfter "_traceNormError") optE (toExpr r.traceNorm)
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

-- A `given` clause printed on the bound's `ensures` line comes back as its own clause …
#guard match cut {} ["  ensures {{ |0⟩_q[0] }} given c[0, 1) = m  within ||Tr_anc(.)||_1 <= e"] with
  | .ok (["ensures {{ |0⟩_q[0] }}", "given c[0, 1) = m"], some (.var "e")) => true
  | _ => false
-- … which the strict reader parses into the block's `given`.
#guard match cut {} ["  requires  0 < n", "  assumes {{ |0⟩_q[0] }}",
    "  ensures {{ |0⟩_q[0] }} given c[0, 1) = m  within ||Tr_anc(.)||_1 <= e"] with
  | .ok (ls, _) => match parseSpecBlock {} "u" (SpecParse.semanticLines ls).1 with
    | .ok b => b.given.isSome && b.ensures.isSome
    | .error _ => false
  | .error _ => false
-- The one-line form is refused by the strict reader without the split.
#guard !(parseSpecBlock {} "u" (SpecParse.semanticLines
  ["  requires  0 < n", "  assumes {{ |0⟩_q[0] }}", "  ensures {{ |0⟩_q[0] }} given c[0, 1) = m"]).1).isOk
-- `given` text inside an assertion that does not close before it is left alone.
#guard splitGiven "assumes {{ |0⟩_q[0] }} given c[0, 1) = m" == ["assumes {{ |0⟩_q[0] }} given c[0, 1) = m"]
-- `ensures unspecified`, however spaced; nothing else.
#guard isUnspecified "ensures    unspecified" && isUnspecified "  ensures unspecified  " &&
  !isUnspecified "ensures {{ |0⟩_q[0] }}" && !isUnspecified "ensures unspecified x"
#guard match cut {} ["  ensures    unspecified  within ||Tr_anc(.)||_1 <= 2 * (pL * NL_g(n))"] with
  | .ok ([l], some _) => isUnspecified l
  | _ => false
-- The bound's names are scope-checked: `NL_g` resolves only in a table that binds it.
#guard boundUnresolved [] (some (.app "NL_g" [.var "n"])) none == ["NL_g"]
#guard boundUnresolved [("NL_g", ⟨["n"], [], .lit 1⟩)] (some (.app "NL_g" [.var "n"])) none == []
#guard boundUnresolved [] none (some (.one .c (.app "f" []), .lit 0)) == ["f"]
-- The located reader's count lines.
#guard countDefines "noise   measure : x\n        N_L = 1\n        N_I = V\n        NL_g(a) = 9\n        NT_g(a) = 0\n\ndefine bit(e, k) = 1\n" ==
  ["define NL_g(a) = 9", "define NT_g(a) = 0"]
#guard stripBodies "params n\ngadget g(a):\n  X q[a]\n\nspec g:\n  requires 0 < a\n" ==
  "params n\nspec g:\n  requires 0 < a\n"

end FormalRV.QParamSpecPPM.TraceNormSurface
