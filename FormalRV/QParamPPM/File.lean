import FormalRV.QParamPPM.Parser

/-!
# Reader of `.qppm` files

`parseFile` reads a file into a `QppmFile`: its parameters, its gadgets and its program, and the
lines of its `define`s and of its `spec` blocks, which are kept as the text they are
(`FormalRV/QParamSpecPPM` reads them). The declaration of the code, the sizes of the checks, the
noise and the hardware are no part of the program and are passed over.
-/

namespace FormalRV.QParamPPM.Parser

open FormalRV.QParam.GateLang FormalRV.QParamPPM
open FormalRV.PPM.Prog
open FormalRV.QParamSpec.ProgParser (splitCommas splitOutside indentOf parseExpr)

set_option autoImplicit false

/-- The widths of `program[q: e, c: e]:`. -/
def parseProgHeader (l : String) : Except String (GExpr × GExpr) := do
  let malformed := s!"expected `program[q: e, c: e]:`, got `{l}`"
  let some fields := inside "program[" "]:" l | throw malformed
  let [q, c] := splitCommas fields | throw malformed
  let some q := inside "q:" "" q | throw malformed
  let some c := inside "c:" "" c | throw malformed
  return (← parseExpr q, ← parseExpr c)

/-- The name and the formals of `gadget name(formals):`. -/
def parseGadgetHeader (l : String) : Except String (String × List String) := do
  let malformed := s!"expected `gadget name(formals):`, got `{l}`"
  let some head := inside "gadget " "):" l | throw malformed
  let [name, formals] := head.splitOn "(" | throw malformed
  return (name.trimAscii.copy, splitCommas formals)

/-- The keys and the values of `{ key: value, … }`, as texts. -/
def keysAndValues (fields : String) : List (String × String) :=
  ((inside "{" "}" fields).map splitCommas |>.getD []).filterMap fun field =>
    (splitOutside ":" field).map fun (key, value) => (key.trimAscii.copy, value.trimAscii.copy)

/-- The words that open a line of the header which is no part of the program. -/
def passedOver : List String := ["code", "codes", "witness", "noise", "machine"]

/-- Read a whole `.qppm` file. -/
def parseFile (src : String) : Except String QppmFile := do
  let raw := (src.splitOn "\n").toArray
  let asWritten (ls : Lines) : List String := ls.map fun (n, _, _) => raw[n - 1]!
  -- The gates of a unit may cancel, which leaves it without statements.
  let body (line : Nat) (under : Lines) : Except String Body := do
    if under.isEmpty then return .nop else return (← parseBlock line 0 under).1
  let mut f : QppmFile := {}
  let mut programs := 0
  let mut rest := layout src
  repeat
    let (line, column, l) :: below := rest | break
    unless column == 0 do throw s!"line {line}: this line stands under nothing: `{l}`"
    let (under, next) := below.span fun (_, i, _) => i > 0
    rest := next
    let (word, text) := firstWord l
    if word == "params" then f := { f with params := f.params ++ splitCommas text }
    else if word == "amps" then f := { f with amps := f.amps ++ splitCommas text }
    else if word == "define" then
      f := { f with defines := f.defines ++ asWritten ((line, column, l) :: under) }
    else if word == "program" then
      let (q, c) ← atLine line (parseProgHeader l)
      programs := programs + 1
      if programs > 1 then throw s!"line {line}: the program is declared twice"
      f := { f with qubits := q, cwidth := c, prog := ← body line under }
    else if word == "gadget" then
      let (name, formals) ← atLine line (parseGadgetHeader l)
      if f.gadgets.any (·.name == name) then
        throw s!"line {line}: gadget `{name}` is declared twice"
      f := { f with gadgets := f.gadgets ++ [⟨name, formals, ← body line under⟩] }
    else if word == "spec" then
      let some unit := inside "" ":" text | throw s!"line {line}: expected `spec name:`"
      f := { f with specs := f.specs ++ [(unit.trimAscii.copy, asWritten under)] }
      for (_, _, clause) in under do
        match firstWord clause with
        | ("requires", condition) => f := { f with requires? := some condition }
        | ("resource", fields) => f := { f with resource? := some (keysAndValues fields) }
        | _ => pure ()
    else unless passedOver.contains word || l == "}" do
      throw s!"line {line}: unknown line `{l}`"
  -- A library has gadgets and no program.
  if programs == 0 && f.gadgets.isEmpty then
    throw "the file has neither a program nor a gadget"
  return f

end FormalRV.QParamPPM.Parser
