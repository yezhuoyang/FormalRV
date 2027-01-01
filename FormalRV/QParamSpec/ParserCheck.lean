import FormalRV.QParamSpec.Show
import FormalRV.QParamSpec.GadgetLibrary
import FormalRV.QParamSpec.Parser.Fixtures
import FormalRV.QParamSpec.QParam.QParamParser
import FormalRV.QParamSpec.Core.ProgramStr

/-!
# Acceptance checks for the `.prog` reader

Build-time checks. The sources of the five exercise programs are read, printed and read again with
the same result, and each of their gadgets is the entry of that name in the library. Small files
show what the reader does with a `spec` block and with `define`, which the second reader,
`QParamParser`, reads in full. The fixtures of programs are in
`FormalRV/QParamSpec/Parser/Fixtures.lean`.

Lake does not track the `.prog` files as inputs of this module. After editing one, run
`lake env lean FormalRV/QParamSpec/ParserCheck.lean`.
-/

namespace FormalRV.QParamSpec.ParserCheck

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.ProgParser

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## The exercise programs -/

/-- Equal gadgets, up to the association of `seq`, which a text does not carry. -/
private def sameDef (a b : GadgetDef) : Bool :=
  a.name == b.name && a.params == b.params && nSeq a.body == nSeq b.body

#eval show IO Unit from do
  for (name, src) in
      [ ("DJ", program_str "../../FormalRV/Examples/DJ/DJLegacy.prog")
      , ("Grover", program_str "../../FormalRV/Examples/Grover/GroverLegacy.prog")
      , ("MeasAdder", program_str "../../FormalRV/Examples/MeasAdder/MeasAdderLegacy.prog")
      , ("Lookup", program_str "../../FormalRV/Examples/Lookup/LookupLegacy.prog")
      , ("Shor", program_str "../../FormalRV/Examples/Shor/ShorLegacy.prog") ] do
    match parseChecked src with
    | .error e => throw <| IO.userError s!"{name}: {e}"
    | .ok f =>
      unless (Show.roundTrips src).toOption == some true do
        throw <| IO.userError s!"{name}: the printed program is read as another one"
      for d in f.env do
        unless (GadgetLibrary.fullEnv.find? (·.name == d.name)).any (sameDef d) do
          throw <| IO.userError s!"{name}: gadget `{d.name}` is not the one of the library"

/-! ## The `spec` block

`GExpr.eval` returns `0` for a name that nothing binds, so `requires 0 < nn` with a misspelled name
is false everywhere, and every theorem with that precondition is vacuous. -/

private def program : List String := ["program[q: n + 4, c: 1]:", "  measure 0 -> c[0]"]

#eval check "the scope of `requires`" (["params n", "arrays T"] ++ program ++ ["spec program:"])
  [ ⟨"a parameter and `dim`", "accepted", ["  requires 0 < n ∧ n + 1 ≤ dim"]⟩
  , ⟨"a name that is not declared", "specFreeName", ["  requires 0 < nn"]⟩
  , ⟨"an array", "accepted", ["  requires 0 < T[0]"]⟩
  , ⟨"an array that is not declared", "specArrayRead", ["  requires 0 < U[0]"]⟩
  , ⟨"a variable of the quantifiers before it", "accepted", ["  ∀ i < n .", "  requires i < n"]⟩ ]

#eval check "the units of specifications" (["params n"] ++ program)
  [ ⟨"a unit that is not declared", "specUnknownUnit", ["spec other:", "  requires 0 < n"]⟩
  , ⟨"two specifications of one unit", "specDuplicateUnit",
      ["spec program:", "  requires 0 < n", "spec program:", "  requires n < 9"]⟩ ]

#eval check "the lines of a specification" (["params n"] ++ program ++ ["spec program:"])
  [ ⟨"no proposition", "parse error", ["  requires"]⟩
  , ⟨"half a comparison", "parse error", ["  requires 0 <"]⟩
  , ⟨"an unknown line", "parse error", ["  ensuring none"]⟩
  , ⟨"`assumes` with a state", "accepted", ["  requires 0 < n", "  assumes {{ |0⟩_q[0, n) }}"]⟩
  , ⟨"`assumes` without a state", "parse error", ["  requires 0 < n", "  assumes none"]⟩
  , ⟨"a state of wires", "accepted", ["  requires 0 < n", "  ensures {{ |0⟩_q[0, n) }}"]⟩
  , ⟨"a state of records, which hold numbers", "parse error",
      ["  requires 0 < n", "  ensures {{ |0⟩_c[0, 1) }}"]⟩
  , ⟨"a `resource` line over three lines", "accepted",
      ["  requires 0 < n", "  resource { toffoli: 0, t: 0, clifford: 3*n + 2, rot: 0, meas: n,"
      , "             depth: 4, width: n + 1, ops: 4*n + 2,", "             qubits: n + 1 }"]⟩ ]

#eval check "the header" []
  [ ⟨"`dim` as a parameter", "specDimDeclared", ["params n, dim", "program[q: n]:", "  H(0)"]⟩
  , ⟨"a `spec` block before its unit", "accepted",
      [ "params n", "define f(x) = x", "spec program:", "  requires 0 < n"
      , "program[q: n]:", "  H(0)" ]⟩
  , ⟨"the same block after it", "accepted",
      [ "params n", "define f(x) = x", "program[q: n]:", "  H(0)"
      , "spec program:", "  requires 0 < n" ]⟩ ]

/-! ## `define`

This reader passes over the `define`s: `GExpr` has no `Σ`, no `sqrt` and no recursion. In a
`requires` it takes a call of a declared one (`calledDefine`), and `QParamParser` reads the same
text in full. -/

private def defines : List String :=
  [ "params n, m", "amps α"
  , "define bit(e, k)           = (e >> k) % 2"
  , "define zeroBits(0, s)      = 0"
  , "define zeroBits(k+1, s)    = zeroBits(k, s) + (if bit(s, k) = 0 then 1 else 0)"
  , "define popCountBelow(w, e) = Σ i < w . bit(e, i)"
  , "define djDepth(w, a)       = if w = 0 then 4 else w + 5"
  , "define grvSin(w)           = 1 / sqrt(2^w)"
  , "define wrapped(x, y)       = x"
  , "                           + y" ]

#eval check "calls of a `define`" defines
  [ ⟨"in a `requires`", "accepted",
      program ++ ["spec program:", "  requires 0 < popCountBelow(n, m)"]⟩
  , ⟨"one that is not declared", "parse error",
      program ++ ["spec program:", "  requires other(n) = 1"]⟩
  , ⟨"in a program", "parse error", ["program[q: n + 4]:", "  X(bit(n, 1))"]⟩ ]

#eval show IO Unit from do
  let src := String.intercalate "\n" (defines ++ program ++ ["spec program:", "  requires 0 < n"])
  match Parser.parseSpecFile src with
  | .error e => throw <| IO.userError s!"`QParamParser` refuses the `define`s: {e}"
  | .ok f =>
    let got := f.defenv.map (fun (name, d) => (name, d.params.length))
    unless got == [ ("bit", 2), ("zeroBits", 2), ("popCountBelow", 2), ("djDepth", 2)
                  , ("grvSin", 1), ("wrapped", 2) ] do
      throw <| IO.userError s!"`QParamParser` reads other `define`s: {got}"

end FormalRV.QParamSpec.ParserCheck
