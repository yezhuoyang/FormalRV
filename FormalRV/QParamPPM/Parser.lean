import FormalRV.QParamPPM.Ast
import FormalRV.QParamSpec.Parser

/-!
# Reader of `.qppm` statements

The statements of a `.qppm` program, read into `QParamPPMAST`; `Render.lean` is the printer. Index
expressions, conditions, loop heads and the column rule of blocks are those of a `.prog`
(`FormalRV/QParamSpec/Parser.lean`). The statements of one line are

    measure P -> c[e]                                     or `-> m[e]`
    frame P
    frame([-]pi/2^e) P
    rot P by [-]pi/2^e
    ppmrot([-]pi/2^e) P with n magic states anc[lo,hi) c[lo,hi)
    gate X q[a]      gate CX q[a], q[b]      gate CCX q[a], q[b], q[c]
    prepare |T> -> anc[e]                                 or `|CCZ>`, `|Y+>`, `|AutoCCZ>`
    parity m[d] <- ⊕ v < n . (c[e] ∧ condition)
    name(a, …) @ id()                                     or `@ shift(e)`, or after `uncompute`

and a block stands under `for …:`, `if …:` with an optional `else:`, `when c[e]:`, `when !c[e]:` and
`@ shift(e):`. A Pauli product `P` names the register of every factor, as in `Z q[0] X anc[i]`.
-/

namespace FormalRV.QParamPPM.Parser

open FormalRV.QParam.GateLang FormalRV.QParamPPM
open FormalRV.PPM.Prog
open FormalRV.QParamSpec.ProgParser
  (drp drpR splitCommas splitOutside stripComment indentOf nameChar parseExpr parsePred parseLoop)

set_option autoImplicit false

/-! ## Words and sites -/

/-- The text between `opening` and `closing`, if `s` begins and ends with them. -/
def inside (opening closing s : String) : Option String :=
  let s := s.trimAscii.copy
  if s.startsWith opening && s.endsWith closing then
    some (drpR (drp s opening.length) closing.length)
  else none

/-- The first word of a line and the text after it. -/
def firstWord (l : String) : String × String :=
  let word := (l.takeWhile nameChar).toString
  (word, (drp l word.length).trimAscii.copy)

/-- The text cut after each bracket that closes to the outside: `Z q[0] Z q[1]` is two pieces. -/
def pieces (s : String) : List String := Id.run do
  let mut done : List String := []
  let mut piece := ""
  let mut depth := 0
  for ch in s.toList do
    piece := piece.push ch
    if ch == '(' || ch == '[' then depth := depth + 1
    else if ch == ')' || ch == ']' then
      depth := depth - 1
      if depth == 0 then
        done := done ++ [piece.trimAscii.copy]
        piece := ""
  return if piece.trimAscii.isEmpty then done else done ++ [piece.trimAscii.copy]

/-- `q[e]`, for the register `register`. -/
def parseSite (register s : String) : Except String GExpr :=
  match inside (register ++ "[") "]" s with
  | some e => parseExpr e
  | none => throw s!"expected `{register}[e]`, got `{s}`"

/-- `register[lo,hi)`. -/
def parseRange (register s : String) : Except String (GExpr × GExpr) :=
  match (inside (register ++ "[") ")" s).map splitCommas with
  | some [lo, hi] => return (← parseExpr lo, ← parseExpr hi)
  | _ => throw s!"expected `{register}[lo,hi)`, got `{s}`"

/-- `c[e]`, a record of the program, or `m[e]`, an outcome of a compiled measurement. -/
def parseSlot (s : String) : Except String CSite := do
  if let some e := inside "c[" "]" s then return ⟨← parseExpr e, .c⟩
  if let some e := inside "m[" "]" s then return ⟨← parseExpr e, .m⟩
  throw s!"expected `c[e]` or `m[e]`, got `{s}`"

/-- `X q[e]` or `X anc[e]`, and the same with `Y` and `Z`. -/
def parseFactor (s : String) : Except String PFactorS := do
  let (letter, site) := firstWord s
  let kind ← match letter with
    | "X" => pure PKind.x
    | "Y" => pure PKind.y
    | "Z" => pure PKind.z
    | _ => throw s!"expected a factor such as `Z q[e]` or `X anc[e]`, got `{s}`"
  if site.startsWith "anc" then return ⟨← parseSite "anc" site, kind, .anc⟩
  return ⟨← parseSite "q" site, kind, .q⟩

/-- A Pauli product, which has at least one factor. -/
def parsePauli (s : String) : Except String (List PFactorS) := do
  let factors ← (pieces s).mapM parseFactor
  if factors.isEmpty then throw "a Pauli product has at least one factor"
  return factors

/-- `pi/2^e` or `-pi/2^e`: whether the sign is there, and `e`. -/
def parseAngle (s : String) : Except String (Bool × GExpr) := do
  let t := s.trimAscii.copy
  let (negative, t) := if t.startsWith "-" then (true, (drp t 1).trimAscii.copy) else (false, t)
  unless t.startsWith "pi/2^" do throw s!"expected `pi/2^e` or `-pi/2^e`, got `{s}`"
  return (negative, ← parseExpr (drp t 5))

/-- `(angle) P`. -/
def parseTurn (s : String) : Except String RotSym := do
  let angle :: factors := pieces s | throw "expected `(pi/2^e) P`"
  let some angle := inside "(" ")" angle | throw s!"expected `(pi/2^e) P`, got `{s}`"
  let (negative, e) ← parseAngle angle
  return ⟨negative, e, ← parsePauli (" ".intercalate factors)⟩

/-! ## Statements of one line -/

/-- `n magic states anc[lo,hi) c[lo,hi)`, what the synthesis of the rotation may use. -/
private def synthesised (r : RotSym) (s : String) : Except String Body := do
  let some (count, sites) := splitOutside "magic states" s
    | throw s!"expected `n magic states anc[lo,hi) c[lo,hi)`, got `{s}`"
  let [anc, records] := pieces sites
    | throw s!"expected `anc[lo,hi) c[lo,hi)` after `magic states`, got `{sites}`"
  let (ancLo, ancHi) ← parseRange "anc" anc
  let (recLo, recHi) ← parseRange "c" records
  return .ppmRot r.neg r.axis r.exp (← parseExpr count) ancLo ancHi recLo recHi

/-- `X q[a]`, `CX q[a], q[b]` or `CCX q[a], q[b], q[c]`. -/
private def parseGate (s : String) : Except String Body := do
  let (name, operands) := firstWord s
  match name, ← (splitCommas operands).mapM (parseSite "q") with
  | "X", [a] => return .gate (.X a)
  | "CX", [a, b] => return .gate (.CX a b)
  | "CCX", [a, b, c] => return .gate (.CCX a b c)
  | _, _ => throw s!"expected `X` on one wire, `CX` on two or `CCX` on three, got `{s}`"

/-- `state -> anc[e]`. -/
private def parsePrepare (s : String) : Except String Body := do
  let some (state, site) := splitOutside "->" s | throw s!"expected `prepare |T> -> anc[e]`"
  let site ← parseSite "anc" site
  match state.trimAscii.copy with
  | "|T>" => return .prepMagic .tState site
  | "|CCZ>" => return .prepMagic .cczState site
  | "|Y+>" => return .prepMagic .yState site
  | "|AutoCCZ>" => return .prepAutoCcz site
  | state => throw s!"expected `|T>`, `|CCZ>`, `|AutoCCZ>` or `|Y+>`, got `{state}`"

/-- `m[d] <- ⊕ v < n . (c[e] ∧ condition)`, the parity of the records that the condition selects. -/
private def parseParity (s : String) : Except String Body := do
  let malformed := s!"expected `parity m[d] <- ⊕ v < n . (c[e] ∧ condition)`, got `{s}`"
  let some (result, sum) := splitOutside "<-" s | throw malformed
  let some range := inside "⊕" "" sum | throw malformed
  let some (range, term) := splitOutside "." range | throw malformed
  let some (v, n) := splitOutside "<" range | throw malformed
  let some term := inside "(" ")" term | throw malformed
  let some (slot, condition) := splitOutside "∧" term | throw malformed
  let (p, negated) ← parsePred condition
  if negated then throw s!"the condition of a parity cannot be negated: `{condition}`"
  return .parityC v.trimAscii.copy (← parseExpr n) (← parseSlot slot) p (← parseSlot result)

/-- `name(a, …)` at its placement. A call without a placement is at `id()`. -/
private def parseCall (call place : String) : Except String Body := do
  let (reversed, call) :=
    if call.startsWith "uncompute " then (true, drp call 10) else (false, call)
  let name := ((call.splitOn "(").headD "").trimAscii.copy
  let some arguments := inside (name ++ "(") ")" call | throw s!"unknown statement `{call}`"
  let place ← match inside "shift(" ")" place, place.trimAscii.copy with
    | some e, _ => pure (.gen (.add (← parseExpr e) (.var idxVar)))
    | _, "id()" => pure MapExpr.idM
    | _, place => throw s!"a call is placed by `id()` or `shift(e)`, got `{place}`"
  return .call (if reversed then revPrefix ++ name else name)
    (← (splitCommas arguments).mapM parseExpr) place

/-- A statement that stands on one line. -/
def parseLeaf (l : String) : Except String Body := do
  if let some (call, place) := splitOutside "@" l then return ← parseCall call place
  let (word, text) := firstWord l
  match word with
  | "measure" =>
      let some (P, slot) := splitOutside "->" text
        | throw "expected `measure P -> c[e]` or `measure P -> m[e]`"
      return .measP (← parsePauli P) (← parseSlot slot)
  | "frame" =>
      if text.startsWith "(" then return .frameC (← parseTurn text)
      return .frameP (← parsePauli text)
  | "rot" =>
      let some (P, angle) := splitOutside "by" text | throw "expected `rot P by pi/2^e`"
      let (negative, e) ← parseAngle angle
      return .rot ⟨negative, e, ← parsePauli P⟩
  | "ppmrot" =>
      let some (turn, resource) := splitOutside "with" text
        | throw "expected `ppmrot(pi/2^e) P with n magic states anc[lo,hi) c[lo,hi)`"
      synthesised (← parseTurn turn) resource
  | "gate" => parseGate text
  | "prepare" => parsePrepare text
  | "parity" => parseParity text
  | _ => parseCall l "id()"

/-! ## Blocks -/

/-- The lines of a program that are not empty: number, column, and text without its comment. -/
abbrev Lines := List (Nat × Nat × String)

/-- The lines of a text. -/
def layout (src : String) : Lines :=
  (src.splitOn "\n").zipIdx.filterMap fun (raw, i) =>
    let l := (stripComment raw).trimAscii.copy
    if l.isEmpty then none else some (i + 1, indentOf raw, l)

/-- Add the number of its line to a message. -/
def atLine {α : Type} (line : Nat) : Except String α → Except String α :=
  Except.mapError (s!"line {line}: " ++ ·)

/-- Statements in a row, nested to the right. -/
def seqAll : List Body → Body
  | [] => .nop
  | [b] => b
  | b :: bs => .app b (seqAll bs)

mutual

/-- The block under the line `line`, which stands in the column `outer`. It has at least one
statement, and all of them stand in one column. -/
partial def parseBlock (line outer : Nat) (ls : Lines) : Except String (Body × Lines) := do
  let (_, column, _) :: _ := ls | throw s!"line {line}: no statements under this line"
  unless column > outer do throw s!"line {line}: no statements under this line"
  let mut done : Array Body := #[]
  let mut rest := ls
  repeat
    let (n, i, l) :: more := rest | break
    if i ≤ outer then break
    unless i == column do throw s!"line {n}: this line starts in column {i}, its block in {column}"
    let (statement, more) ← parseStmt n i l more
    done := done.push statement
    rest := more
  return (seqAll done.toList, rest)

/-- One statement, with the block under it where the line ends with `:`. -/
partial def parseStmt (line column : Nat) (l : String) (rest : Lines) :
    Except String (Body × Lines) := do
  unless l.endsWith ":" do return (← atLine line (parseLeaf l), rest)
  let (body, rest) ← parseBlock line column rest
  let (word, text) := firstWord (drpR l 1)
  match word with
  | "for" =>
      return (match ← atLine line (parseLoop text) with
        | .up v lo hi => .forRange v lo hi body
        | .headFirst v lo hi => .forRangeH v lo hi body
        | .down v hi => .forRangeDown v hi body, rest)
  | "when" =>
      if let some slot := inside "!" "" text then
        return (.condNot (← atLine line (parseSlot slot)) body, rest)
      return (.cond (← atLine line (parseSlot text)) body, rest)
  | "if" =>
      let (p, negated) ← atLine line (parsePred text)
      let choice (a b : Body) : Body := if negated then .ite p b a else .ite p a b
      -- An `else` in another column belongs to an outer `if`.
      let (n, i, "else:") :: under := rest | return (choice body .nop, rest)
      unless i == column do return (choice body .nop, rest)
      let (other, rest) ← parseBlock n i under
      return (choice body other, rest)
  | _ =>
      let some offset := inside "@ shift(" ")" (drpR l 1)
        | throw s!"line {line}: unknown statement `{l}`"
      return (.embed (← atLine line (parseExpr offset)) body, rest)

end

end FormalRV.QParamPPM.Parser
