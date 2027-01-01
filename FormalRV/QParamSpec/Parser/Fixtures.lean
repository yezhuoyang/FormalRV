import FormalRV.QParamSpec.Parser.FileAndChecks

/-!
# Small `.prog` files that the reader must accept or refuse

Each fixture names the verdict it must get: `accepted`, `parse error`, or the constructor of
`ProgParser.Err` that refuses it. Next to most refusals stands an accepted file that differs from it
in one place, so that the refusal is known to come from that place. A wrong verdict stops the build.

`FormalRV/QParamSpec/ParserCheck.lean` has the fixtures of the `spec` block and of `define`.
-/

namespace FormalRV.QParamSpec.ParserCheck

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.ProgParser

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- The name of the constructor of a refusal. -/
def clauseOf (e : Err) : String :=
  let word := (reprStr e).toList.takeWhile (fun c => !c.isWhitespace)
  ((String.ofList word).splitOn ".").getLastD ""

/-- The verdict on a source. -/
def verdictOf (src : String) : String :=
  match parseFile src with
  | .error _ => "parse error"
  | .ok f    => match checkFile (resolveRecArgs f) with
                | .error e => clauseOf e
                | .ok _    => "accepted"

/-- A source, what it shows, and the verdict it must get. -/
structure Fixture where
  why     : String
  verdict : String
  lines   : List String

/-- Check the fixtures of one subject. `header` stands before the lines of each. -/
def check (subject : String) (header : List String) (fixtures : List Fixture) : IO Unit := do
  for x in fixtures do
    let got := verdictOf (String.intercalate "\n" (header ++ x.lines))
    unless got == x.verdict do
      throw <| IO.userError s!"{subject}, {x.why}: expected {x.verdict}, got {got}"

private def header : List String := ["params n", "arrays T", "map id()(i) = i"]

/-! ## Blocks

A block is given by indentation with spaces, and its first statement fixes its column. -/

/-- The body of the program of a source. -/
private def bodyOf (src : String) : Except String Circ :=
  (parseFile src).map (fun f => nSeq f.prog)

/-- The same program, indented by `k` spaces. -/
private def indented (k : Nat) : String :=
  let sp (depth : Nat) : String := String.ofList (List.replicate (depth * k) ' ')
  String.intercalate "\n"
    [ "params n", "program[q: n + 4]:"
    , sp 1 ++ "for 0 ≤ i < n:", sp 2 ++ "if i = 0:", sp 3 ++ "X(0)"
    , sp 2 ++ "else:", sp 3 ++ "X(1)", "", sp 2 ++ "X(2)", sp 1 ++ "# a comment", sp 1 ++ "X(3)" ]

#eval show IO Unit from do
  let .ok two := bodyOf (indented 2) | throw <| IO.userError "two spaces are refused"
  let expected : Circ :=
    .seq (.forRange "i" (.lit 0) (.var "n")
      (.seq (.ite (.isZero (.var "i")) (.X (.lit 0)) (.X (.lit 1))) (.X (.lit 2)))) (.X (.lit 3))
  unless two == expected do throw <| IO.userError "two spaces are misread"
  for k in [1, 3, 4, 8] do
    match bodyOf (indented k) with
    | .ok body => unless body == two do throw <| IO.userError s!"{k} spaces change the program"
    | .error e => throw <| IO.userError s!"{k} spaces are refused: {e}"

#eval check "blocks" (header ++ ["program[q: 4]:"])
  [ ⟨"one column", "accepted", ["  X(0)", "  X(1)"]⟩
  , ⟨"a statement deeper than the one above it", "parse error", ["  X(0)", "    X(1)"]⟩
  , ⟨"a statement between two columns", "parse error", ["    X(0)", "  X(1)"]⟩
  , ⟨"a loop without statements", "parse error", ["  for 0 ≤ i < 4:", "  X(0)"]⟩
  , ⟨"an `else` without statements", "parse error",
      ["  if n = 0:", "    X(0)", "  else:", "  X(1)"]⟩
  , ⟨"an `else` in another column", "parse error",
      ["  if n = 0:", "    X(0)", "   else:", "    X(1)"]⟩ ]

/-! ## Expressions and conditions

The compiler reads the same text (`compiler/lib/syntax/prog_parser.ml`), so each form has one
reading. -/

#eval show IO Unit from do
  let n : GExpr := .var "n"
  let m : GExpr := .var "m"
  let min2 (a b c d : GExpr) : GExpr := .ifLt a b c d
  for (text, expected) in
      [ ("1 + if n < m then 2 else n - 2", GExpr.add (.lit 1) (min2 n m (.lit 2) (.sub n (.lit 2))))
      , ("(if n < m then 2 else n) - 2", .sub (min2 n m (.lit 2) n) (.lit 2))
      , ("if n < m then if m < n then 1 else 2 else 3",
          min2 n m (min2 m n (.lit 1) (.lit 2)) (.lit 3))
      , ("T[T[n] + 1]", .idx "T" (.add (.idx "T" n) (.lit 1))) ] do
    match parseExpr text with
    | .ok e => unless e == expected do throw <| IO.userError s!"`{text}` is read as {e.pretty}"
    | .error e => throw <| IO.userError s!"`{text}` is refused: {e}"
  for text in ["3n", "n m", "n +", "T[n", "if n < m then 1"] do
    if let .ok e := parseExpr text then throw <| IO.userError s!"`{text}` is read as {e.pretty}"

#eval show IO Unit from do
  let bit : GPred := .testBit (.var "n") (.var "k")
  for (text, expected) in
      [ ("(n >> k) % 2 = 1", (bit, false)), ("(n >> k) % 2 ≠ 0", (bit, false))
      , ("(n >> k) % 2 = 0", (bit, true)), ("not (n >> k) % 2 = 0", (bit, false))
      , ("n = 0", (.isZero (.var "n"), false)), ("n != 0", (.nonzero (.var "n"), false)) ] do
    match parsePred text with
    | .ok p => unless p == expected do throw <| IO.userError s!"`{text}` is misread: {repr p}"
    | .error e => throw <| IO.userError s!"`{text}` is refused: {e}"
  -- A comparison of two numbers has the value of the comparison at every pair of small numbers.
  for (op, meaning) in
      [ ("=", fun a b => decide (a = b)), ("≠", fun a b => decide (a ≠ b))
      , ("<", fun a b => decide (a < b)), (">", fun a b => decide (a > b))
      , ("≤", fun a b => decide (a ≤ b)), ("≥", fun a b => decide (a ≥ b))
      , ("!=", fun (a b : Nat) => decide (a ≠ b)), ("<=", fun a b => decide (a ≤ b))
      , (">=", fun a b => decide (a ≥ b)) ] do
    let .ok (p, negated) := parsePred s!"n {op} m" | throw <| IO.userError s!"`n {op} m` is refused"
    for a in List.range 4 do
      for b in List.range 4 do
        unless (p.eval [("n", a), ("m", b)] [] != negated) == meaning a b do
          throw <| IO.userError s!"`n {op} m` is wrong at {a}, {b}"
  for text in ["n", "(n >> k) % 2 = 2", "n = ", "bit k of n"] do
    if let .ok p := parsePred text then throw <| IO.userError s!"`{text}` is read as {repr p}"

/-! ## Declarations and names -/

#eval check "declarations" []
  [ ⟨"a program and a gadget", "accepted",
      [ "params n", "map id()(i) = i", "gadget g[q: 1](a):", "  X(0)"
      , "program[q: 4]:", "  g(n) @ id()" ]⟩
  , ⟨"a gadget without `q:`", "parse error",
      ["params n", "gadget g[c: 1](a):", "  X(0)", "program[q: 4]:", "  X(0)"]⟩
  , ⟨"a specification before its unit", "accepted",
      ["params n", "spec main:", "  requires 1 ≤ n", "program main[q: n]:", "  X(0)"]⟩
  , ⟨"a program of no name", "parse error", ["params n", "program 2b[q: n]:", "  X(0)"]⟩
  , ⟨"a header line `qubits`", "parse error", ["params n", "qubits n", "program[q: n]:", "  X(0)"]⟩
  , ⟨"a header line `records`", "parse error",
      ["params n", "records 4", "program[q: n]:", "  X(0)"]⟩
  , ⟨"a gadget declared twice", "parse error",
      [ "params n", "gadget g[q: 1](a):", "  X(0)", "gadget g[q: 1](a):", "  H(0)"
      , "program[q: 4]:", "  X(0)" ]⟩
  , ⟨"a header line over two lines, the code, the sizes of the checks and the hardware", "accepted",
      ["params n", "params m, a", "code surface d=3", "witness n=4, m=5", "machine {"
      , "  atoms: 100", "}", "map pair(x, y) = [x,", "  y]"
      , "program[q: n + m + a + 1]:", "  X(0)"]⟩ ]

#eval check "names" (header ++ ["gadget g[q: a + 1](a):", "  X(a)"])
  [ ⟨"parameters, arrays and loop variables", "accepted",
      ["program[q: 4]:", "  for 0 ≤ i < n:", "    X(T[i])"]⟩
  , ⟨"a wire of no declared name", "freeName", ["program[q: 4]:", "  X(m)"]⟩
  , ⟨"a loop variable after its loop", "freeName",
      ["program[q: 4]:", "  for 0 ≤ i < n:", "    X(i)", "  X(i)"]⟩
  , ⟨"an array without a declaration", "freeName", ["program[q: 4]:", "  X(U[0])"]⟩
  , ⟨"a formal of another gadget", "freeName", ["program[q: 4]:", "  X(a)"]⟩
  , ⟨"a width of no declared name", "freeName", ["program[q: m]:", "  X(0)"]⟩ ]

/-! ## Calls -/

#eval check "calls" (header ++ ["gadget g[q: 2](a):", "  CX(0, 1)"])
  [ ⟨"an argument is a number and no wire", "accepted", ["program[q: 4]:", "  g(100) @ id()"]⟩
  , ⟨"no placement", "parse error", ["program[q: 4]:", "  g(1)"]⟩
  , ⟨"no placement of an inverse", "parse error", ["program[q: 4]:", "  uncompute g(1)"]⟩
  , ⟨"two arguments for one formal", "gadgetArity", ["program[q: 4]:", "  g(1, 2) @ id()"]⟩
  , ⟨"a gadget that is not declared", "unknownGadget", ["program[q: 4]:", "  h(1) @ id()"]⟩ ]

-- `Circ.reverse` has no adjoint for an `Rz`, and a measurement has none. The check follows the
-- calls.
#eval check "uncompute" (header ++
    [ "gadget rot[q: 4](a):", "  Rz(0, 2)"
    , "gadget meas[q: 4, c: cb + 1](cb):", "  measure 0 -> c[cb]"
    , "gadget safe[q: 4](a):", "  CCX(0, 1, 2)", "gadget wrap[q: 4](a):", "  rot(a) @ id()"
    , "gadget down[q: 4](a):", "  X(a)", "  if a > 0:", "    down(a - 1) @ id()"
    , "program[q: 4, c: 4]:" ])
  [ ⟨"a reversible gadget", "accepted", ["  uncompute safe(n) @ id()"]⟩
  , ⟨"a gadget that calls itself", "accepted", ["  uncompute down(3) @ id()"]⟩
  , ⟨"a rotation", "irreversible", ["  uncompute rot(n) @ id()"]⟩
  , ⟨"a rotation in a gadget that it calls", "irreversible", ["  uncompute wrap(n) @ id()"]⟩
  , ⟨"a measurement", "irreversible", ["  uncompute meas(0) @ id()"]⟩ ]

/-! ## Widths -/

#eval check "widths" header
  [ ⟨"wires below `q:`", "accepted",
      ["program[q: 2 * n + 1]:", "  for 0 ≤ i < n:", "    X(2 * i + 1)"]⟩
  , ⟨"a wire at `q:`", "wireOutOfWidth", ["program[q: 4]:", "  X(4)"]⟩
  , ⟨"slots below `c:`", "accepted",
      ["program[q: 4, c: n]:", "  for 0 ≤ i < n:", "    measure 0 -> c[i]"]⟩
  , ⟨"a slot at `c:`", "slotOutOfWidth",
      ["program[q: 4, c: 2]:", "  measure 0 -> c[0]", "  measure 1 -> c[1]", "  measure 2 -> c[2]"]⟩
  , ⟨"records without `c:`", "undeclaredRecords", ["program[q: 4]:", "  measure 0 -> c[0]"]⟩
  , ⟨"records of a callee without `c:`", "undeclaredRecords",
      ["gadget m[q: 1, c: cb + 1](cb):", "  measure 0 -> c[cb]", "program[q: 4]:", "  m(0) @ id()"]⟩
  , ⟨"a loop variable with the name of a parameter in `q:`", "accepted",
      ["program[q: n + 1]:", "  for 0 ≤ n < 2:", "    X(n + 1)"]⟩ ]

/-! ## Records

Records start at `0` and a write is an XOR, so a slot is written once. The order of the slots is
free, since each measurement names its own. -/

#eval check "records" (header ++ ["program[q: 4, c: 8]:"])
  [ ⟨"a slot written and read", "accepted", ["  measure 0 -> c[0]", "  when c[0]:", "    X(1)"]⟩
  , ⟨"slots in another order, with a gap", "accepted",
      ["  measure 0 -> c[5]", "  measure 1 -> c[2]"]⟩
  , ⟨"a slot written twice", "slotWrittenTwice", ["  measure 0 -> c[0]", "  measure 1 -> c[0]"]⟩
  , ⟨"a slot written in both branches of an `if`", "accepted",
      ["  if n = 0:", "    measure 0 -> c[0]", "  else:", "    measure 1 -> c[0]"]⟩
  , ⟨"a slot that is not written, which reads as 0", "accepted", ["  when c[0]:", "    X(1)"]⟩
  , ⟨"the same slot in every round of a loop", "slotWrittenInEveryRound",
      ["  for 0 ≤ i < 2:", "    measure 0 -> c[0]"]⟩
  , ⟨"the same slot in every round of a descending loop", "slotWrittenInEveryRound",
      ["  for 2 > i ≥ 0:", "    measure 0 -> c[0]"]⟩
  , ⟨"the same slot in every round of an outer loop", "slotWrittenInEveryRound",
      ["  for 0 ≤ i < 2:", "    for 0 ≤ j < n:", "      measure 0 -> c[j]"]⟩
  , ⟨"the same slot in a loop of one round", "accepted",
      ["  for 0 ≤ i < 1:", "    measure 0 -> c[0]"]⟩
  , ⟨"a slot in the one round that a branch chooses", "accepted",
      ["  for 0 ≤ i < 2:", "    if i = 0:", "      measure 0 -> c[0]"]⟩
  , ⟨"one slot for each round", "accepted", ["  for n > i ≥ 0:", "    measure 0 -> c[n - 1 - i]"]⟩
  , ⟨"a parity of slots", "accepted",
      [ "  for 0 ≤ i < 4:", "    measure i -> c[i]"
      , "  when ⊕ j < 4 . (c[j] ∧ j < 2):", "    X(0)" ]⟩ ]

/-- Gadgets that write one slot at their base. -/
private def writers : List String :=
  [ "gadget one[q: 3, c: cb + 1](cb):", "  measure 0 -> c[cb]"
  , "gadget other[q: 3, c: cb + 1](cb):", "  measure 2 -> c[cb]" ]

#eval check "records of calls in a program" (header ++ writers ++
    ["gadget reader[q: 3](cb):", "  when c[cb]:", "    X(0)", "program[q: 4, c: 8]:"])
  [ ⟨"two slots", "accepted", ["  one(0) @ id()", "  one(1) @ id()"]⟩
  , ⟨"a slot beyond the register", "slotOutOfWidth", ["  one(8) @ id()"]⟩
  , ⟨"two calls with one base", "slotWrittenTwice", ["  one(0) @ id()", "  one(0) @ id()"]⟩
  , ⟨"two gadgets with one base", "slotWrittenTwice", ["  one(0) @ id()", "  other(0) @ id()"]⟩
  , ⟨"a measurement and a call with one base", "slotWrittenTwice",
      ["  measure 1 -> c[0]", "  one(0) @ id()"]⟩
  , ⟨"one base in the two branches of an `if`", "accepted",
      ["  if n ≠ 0:", "    one(0) @ id()", "  else:", "    other(0) @ id()"]⟩
  , ⟨"one base in every round of a loop", "slotWrittenInEveryRound",
      ["  for 0 ≤ i < 3:", "    one(0) @ id()"]⟩
  , ⟨"one slot read twice, and in every round of a loop", "accepted",
      ["  one(0) @ id()", "  reader(0) @ id()", "  for 0 ≤ i < 3:", "    reader(0) @ id()"]⟩ ]

/-! A gadget takes the base of its records as a formal. -/

#eval check "records of a gadget" (header ++ writers)
  [ ⟨"a slot at no base", "recordAtFixedSlot", ["gadget g[q: 4, c: 1](a):", "  measure 0 -> c[0]"]⟩
  , ⟨"a slot at no base that is read", "recordAtFixedSlot",
      ["gadget g[q: 4, c: 1](a):", "  when c[0]:", "    X(0)"]⟩
  , ⟨"records at two bases", "recBaseAmbiguous",
      ["gadget g[q: 4, c: cb + db + 2](cb, db):", "  one(cb) @ id()", "  one(db) @ id()"]⟩
  , ⟨"a record read at one base and one written at another", "recBaseAmbiguous",
      ["gadget g[q: 4, c: cb + db + 2](cb, db):", "  when c[cb]:", "    X(0)", "  one(db) @ id()"]⟩
  , ⟨"a loop variable that hides the base", "recordAtFixedSlot",
      ["gadget g[q: 4, c: cb + 2](cb):", "  for 0 ≤ cb < 2:", "    measure 0 -> c[cb]"]⟩
  , ⟨"slots above the base, in another order", "accepted",
      ["gadget g[q: 4, c: cb + 8](cb):", "  one(cb + 7) @ id()", "  one(cb) @ id()"]⟩
  , ⟨"the slots of a callee", "accepted",
      ["gadget g[q: 4, c: cb + 1](cb):", "  one(cb) @ id()", "  when c[cb]:", "    X(1)"]⟩
  , ⟨"a slot above the register", "slotOutOfWidth",
      ["gadget g[q: 4, c: cb + 2](cb):", "  measure 0 -> c[cb + 2]"]⟩
  , ⟨"a slot written twice", "slotWrittenTwice",
      ["gadget g[q: 4, c: cb + 2](cb):", "  measure 0 -> c[cb]", "  measure 1 -> c[cb]"]⟩ ]

/-! The records of a program lie above its wires: with `q: n`, the slot `c[k]` is `n + k`, in a
measurement and in the argument of a call. A loop variable of the same name gives way. -/

#eval show IO Unit from do
  let source := String.intercalate "\n" (header ++ writers ++
    [ "program[q: n, c: 4]:", "  for 0 ≤ n < 2:", "    measure 0 -> c[n]", "    one(n + 2) @ id()"
    , "  for 0 ≤ i < 1:", "    one(0) @ id()" ])
  let n : GExpr := .var "n"
  let k : GExpr := .var "__n"
  let expected : Circ :=
    .seq (.forRange "__n" (.lit 0) (.lit 2)
        (.seq (.measure (.lit 0) (.add n k)) (.call "one" [.add n (.add k (.lit 2))] .idM)))
      (.forRange "i" (.lit 0) (.lit 1) (.call "one" [n] .idM))
  match (parseFile source).map resolveRecArgs with
  | .ok f =>
    unless nSeq f.prog == expected do throw <| IO.userError s!"records misplaced: {repr f.prog}"
  | .error e => throw <| IO.userError s!"records: {e}"

end FormalRV.QParamSpec.ParserCheck
