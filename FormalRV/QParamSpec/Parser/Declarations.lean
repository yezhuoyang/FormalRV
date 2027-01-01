-- The namespace `QParamSpec.ProgParser` below differs from the file path; filename/namespace
-- divergence is this repo's convention.
import FormalRV.QParamSpec.Core.Normalise
import FormalRV.QParamSpec.Core.SpecAst
-- The reader of `assumes` and `ensures`, the state language of `GRAMMAR.md` §6, is
-- `QParamParser.parseAssertion`.
import FormalRV.QParamSpec.QParam.QParamParser

/-!
# String helpers and the declarations of a `.prog` file

The string helpers that reconvert `String.Slice` results (`drp`, `drpR`, `splitCommas`,
`stripComment`), the declarations a `.prog` file carries (`MapDef`, `GadgetDecl`, `ProgramDecl`,
`ProgFile`), and the refusal type `Err` with its one spelling `Err.pretty`.
-/

namespace FormalRV.QParamSpec.ProgParser

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (SpecDecl dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §0 String helpers

`String.drop` and `dropEnd` return a `String.Slice`. These wrappers return a `String`. -/

def drp (s : String) (n : Nat) : String := (s.drop n).toString
def drpR (s : String) (n : Nat) : String := (s.dropEnd n).toString

/-- The parts between the commas that stand outside brackets, without the empty ones. -/
def splitCommas (s : String) : List String := Id.run do
  let mut out : List String := []
  let mut cur : String := ""
  let mut depth : Nat := 0
  for ch in s.toList do
    if ch == '(' || ch == '[' then depth := depth + 1; cur := cur.push ch
    else if ch == ')' || ch == ']' then depth := depth - 1; cur := cur.push ch
    else if ch == ',' && depth == 0 then out := out ++ [cur]; cur := ""
    else cur := cur.push ch
  out := out ++ [cur]
  return (out.map (·.trimAscii.copy)).filter (· ≠ "")

def stripComment (l : String) : String :=
  match (l.splitOn "#") with
  | []      => ""
  | h :: _  => h

/-- The number of spaces before the first character of a line. -/
def indentOf (l : String) : Nat := l.length - (l.dropWhile (· == ' ')).toString.length

/-! ## §1 The declarations a `.prog` file carries -/

/-- A named wire map: `map shift(b)(i) = b + i`, or the table form `map pair(x, y) = [x, y]`.
    `params` are the map's parameters; `body` is a `MapExpr` over them and the reserved local
    index `#i` (`GateLang.idxVar`). -/
structure MapDef where
  name   : String
  params : List String
  body   : MapExpr
  deriving Repr, Inhabited, DecidableEq

/-- A gadget, with its declarations.  `width` is the `q:` field, `cwidth` the `c:` field.
    Neither reaches the emitted circuit — `GadgetDef` has no width fields and adding them is a
    frozen-tree change.  They are checker input, and §6 is what spends them. -/
structure GadgetDecl where
  name   : String
  params : List String
  width  : GExpr
  cwidth : GExpr := .lit 0
  body   : Circ
  deriving Repr

-- `Circ` has no `Inhabited` instance, so the two records below get theirs by hand.  `.skip` is
-- the right default and it is not a legal parse result: `parseFile` refuses an empty `program:`
-- and an empty gadget body, so a default value can never be mistaken for a parsed one.
instance : Inhabited GadgetDecl :=
  ⟨{ name := "", params := [], width := .lit 0, cwidth := .lit 0, body := .skip }⟩

/-- Erase the declarations: the `GadgetDef` that the rest of the project uses. The surface syntax
has no docstring, so `doc` is empty, and `FormalRV/QParamSpec/ProgramsQ.lean` compares only `name`,
`params` and `body`. -/
def GadgetDecl.toDef (d : GadgetDecl) : GadgetDef :=
  { name := d.name, params := d.params, body := d.body, doc := "" }

/-! ### Refusals -/

/-- What `checkFile` (§7) refuses. The first argument names the unit. -/
inductive Err where
  | unknownGadget (unit callee : String)
  | gadgetArity (unit callee : String) (expected got : Nat)
  /-- An inverse of a gadget that measures, or that contains an `Rz`: `Rz q k` is
      `diag(1, e^{−iπ/2^k})`, and no `Rz` is its inverse. -/
  | irreversible (unit callee : String)
  /-- A name that is no parameter, array, formal or loop variable. It would be read as `0`. -/
  | freeName (unit name : String)
  /-- A gadget that uses a record at a fixed slot, such as `c[0]`. Two calls of it would use the
  same record. -/
  | recordAtFixedSlot (unit : String) (slot : GExpr)
  /-- A gadget whose records are based at different formals, so that a caller has no one base to
  give it. -/
  | recBaseAmbiguous (unit : String)
  /-- A unit that writes records and has no `c:`. -/
  | undeclaredRecords (unit : String)
  | slotOutOfWidth (unit : String) (slot width : GExpr)
  | wireOutOfWidth (unit : String) (wire width : GExpr)
  | slotWrittenTwice (unit : String) (slot : GExpr)
  | slotWrittenInEveryRound (unit binder : String) (slot : GExpr)
  /-- A `spec <unit>:` for a unit that the file does not declare. -/
  | specUnknownUnit (unit : String)
  | specDuplicateUnit (unit : String)
  /-- An unbound name in a `requires`, which would be read as `0`. -/
  | specFreeName (unit name : String)
  /-- A `requires` that reads an array without a declaration, which would be read as `0`. -/
  | specArrayRead (unit name : String)
  /-- `dim`, the width of the device, as a parameter. The name is reserved (`GRAMMAR.md` §4). -/
  | specDimDeclared
  deriving Repr, DecidableEq

/-- The message of a refusal. -/
def Err.pretty : Err → String
  | .unknownGadget u g => s!"`{u}` calls `{g}`, and no gadget has this name"
  | .gadgetArity u g e n => s!"`{u}`: gadget `{g}` takes {e} argument(s) and is called with {n}"
  | .irreversible u g =>
      s!"`{u}`: `uncompute {g}(…)`: `{g}`, or a gadget that it calls, measures or contains an \
         `Rz`, which `Circ` cannot invert"
  | .freeName u n =>
      s!"`{u}`: `{n}` is not declared, as a parameter, an array, a formal or a loop variable"
  | .recordAtFixedSlot u k =>
      s!"gadget `{u}`: the record c[{k.pretty}] has a fixed slot, which every call of `{u}` would \
         use.  Take the base of the records as a formal: `gadget {u}[…](…, cb)` and `c[cb + …]`"
  | .recBaseAmbiguous u =>
      s!"gadget `{u}`: its records are based at different formals.  Use one base"
  | .undeclaredRecords u =>
      s!"`{u}` writes records and declares none: write `c: <number of records>` beside `q:`"
  | .slotOutOfWidth u k w =>
      s!"`{u}`: the record c[{k.pretty}] is outside the declared register `c: {w.pretty}`"
  | .wireOutOfWidth u q w =>
      s!"`{u}`: wire {q.pretty} is outside the declared register `q: {w.pretty}`"
  | .slotWrittenTwice u k =>
      s!"`{u}`: the record c[{k.pretty}] is written twice.  Records start at 0 and a write is \
         an XOR, so the second outcome would destroy the first.  Use another slot"
  | .slotWrittenInEveryRound u v k =>
      s!"`{u}`: the record c[{k.pretty}] is written in every round of the loop over `{v}`.  Use a \
         slot that depends on `{v}`"
  | .specUnknownUnit u => s!"`spec {u}:`: the file declares no gadget or program `{u}`"
  | .specDuplicateUnit u => s!"`spec {u}:` appears twice"
  | .specFreeName u n =>
      s!"`spec {u}:`: `{n}` is not declared, as a parameter, a formal of `{u}`, a variable of a \
         quantifier or `dim`"
  | .specArrayRead u n => s!"`spec {u}:`: `{n}[…]` reads an array that the file does not declare"
  | .specDimDeclared => "`dim` is the width of the device and cannot be a parameter"

/-- One `program` block.  Named, with its own widths and body — the same shape as a
    `GadgetDecl` minus the formals, because a program takes none. -/
structure ProgramDecl where
  name    : String
  qubits  : GExpr
  records : GExpr
  body    : Circ
  deriving Repr

/-- A whole `.prog` file. -/
structure ProgFile where
  params  : List String := []
  arrays  : List String := []
  /-- The `amps` header, the amplitude families in scope. Pass 1 skips the line as a `Circ`
      declaration and keeps its names: `α(e)` and `f(e)` are the same surface form, and only this
      list tells `QParamParser.parseAssertion` which of the two an `assumes`/`ensures` ket means
      (`SExpr.amp` vs `SExpr.app` — different context fields, so a guess is a silent change of
      meaning, not a parse error). -/
  amps    : List String := []
  /-- `qubits <expr>` — the program's declared width. -/
  qubits  : GExpr := .lit 0
  /-- `records <expr>` — the program's declared measurement-site budget. -/
  records : GExpr := .lit 0
  maps    : List MapDef := []
  gadgets : List GadgetDecl := []
  prog    : Circ := .skip
  /-- The program's name, by which its `spec` block refers to it (`GRAMMAR.md` §9.1). The default
  `"program"` is the name of an anonymous `program[…]:` block. -/
  progName : String := "program"
  /-- Every `program` block of the file, in order. A file may declare more than one: `GE2021.prog`
  has `ge2021Ideal` and `ge2021Semiclassical`, the ideal and the semiclassical readout of one
  algorithm. The fields `prog`, `qubits`, `records` and `progName` above describe the first. -/
  programs : List ProgramDecl := []
  /-- The `spec <unit>:` blocks. This reader keeps the unit, the binders and the `requires` line. -/
  specs   : List SpecDecl := []
  deriving Repr

instance : Inhabited ProgFile := ⟨{}⟩

/-- The gadget environment a file defines. -/
def ProgFile.env (f : ProgFile) : GadgetEnv := f.gadgets.map GadgetDecl.toDef

end FormalRV.QParamSpec.ProgParser
