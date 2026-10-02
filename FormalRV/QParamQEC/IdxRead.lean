/-
  FormalRV.QParamQEC.IdxRead
  ──────────────────────────
  **THE READER FOR `IdxExpr` — one per layer, at the layer that owns the type.**

  `IdxExpr` (`Parametric/Syntax.lean:42`) is the QEC layer's symbolic index type.  Its PRINTER
  (`IdxExpr.fmt`, `:68`) has always lived beside it; its READER lived one layer UP, inside
  `QParamSys/Parser.lean`, because the System surface was the first to need one.

  ⚠ **That placement blocked the `.qec` surface.**  `QParamQEC` is the QEC layer's own surface, so
  importing `QParamSys.Parser` to reach `parseIdx` would point UP: QEC-surface → System-surface.
  The alternative — a second reader inside `QParamQEC` — is the duplication the one-home rule
  forbids, and it would be a reader for a printer it does not sit beside, free to drift from
  `IdxExpr.fmt` in exactly the way `GExpr.prettyP`'s precedence bug drifted from its own.

  ⇒ **THE READER BELONGS TO THE LANGUAGE, NOT TO THE IR.**  `IdxExpr` is the QEC kernel's type and
  stays in `QEC/Parametric/Syntax.lean`; reading `.qec` TEXT is `QParamQEC`'s job, so the reader
  lives here.  `QParamSys/Parser.lean` imports it — System surface reaching DOWN to the QEC surface,
  which is the direction the layering allows.  Nothing is duplicated and nothing points up.

  ⚠ An earlier draft of this file lived in `FormalRV/QEC/Parametric/`.  That was wrong: it put
  language machinery in the IR's home, which is exactly the scattering the owner's rule forbids —
  *"define everything in QParamQEC and QParamSpecQEC"*.

  ## What this reader guarantees, and what it does not

  * It is the EXACT inverse of `IdxExpr.fmt` on precedence: `+`/`-` at 10, `*` at 20 (all left
    associative), `^` at 30 (right associative).  `opInfo` below carries that table, and
    `QParamSys/RoundTrip.lean` is what holds the pair to it.
  * **Every token must be consumed.**  A trailing `)` is a REFUSAL, not a silent truncation — the
    defect class that made `.qppm`'s `parseFor` read `i < (if w1 < m then …)` as the fragment
    `(if w1 `.
  * `/` and `%` bind at `*`'s level and are LEFT associative, matching `IdxExpr.fmt`.

  ⚠ Two recursions carry fuel (`lexAux`, `pExpr`/`pClimb`) because neither is structural on its
  argument.  Both bounds are derived from the token count, so neither can silently truncate: the
  fuel is always enough, and `parseIdx` refuses rather than returning a prefix.

  ⚠⚠⚠ **AND `lexAux` CARRIES AN ACCUMULATOR, WHICH IS NOT STYLE — IT IS THE DIFFERENCE BETWEEN
  READING THE PAPER LISTINGS AND CRASHING ON THEM.**  Written the obvious way —
  `(lexAux f rest).map (Tok.plus :: ·)` — the cons happens AFTER the recursive call returns, so the
  native stack depth is the TOKEN COUNT of the line.  `Gidney2025.sysprog`'s widest line is
  68,044 characters (≈ 20,000 tokens) of `rv_ancillabase` offset arithmetic and Lean died with
  *"deep recursion was detected at 'interpreter'"* — not a parse error with a line number, a
  CRASH, on the largest of the three artifacts whose numbers this whole layer exists to state.
  ★ With `acc` the recursion is a genuine tail call and the depth is 1.  `List.reverse` is
  tail-recursive too, so nothing above is reintroduced at the end.
  ⚠ The repo has taken this exact failure four times before — `costOf`, `parseBlockAcc`, `sortBy`
  and `prettyAt` all carry the same note.  A walk that dies on big inputs is a walk that silently
  stops checking the interesting cases.
-/
import FormalRV.QParamQEC.IdxExpr

namespace FormalRV.QParamQEC

open FormalRV.QEC.Parametric

/-! ## §1. `IdxExpr`, by precedence climbing. -/

/-- Lexical tokens of an index expression. -/
inductive Tok where
  | num (n : Nat)
  | name (s : String)
  | plus | minus | star | caret | lpar | rpar
  /-- `/` and `%` -- truncating division and remainder, at `*`'s precedence. -/
  | slash | percent
  /-- `[` and `]` -- the delimiters of a TABLE READ `name[e]`.  They are their own tokens rather
  than part of the identifier, so the index may be an arbitrary expression. -/
  | lbrack | rbrack
  | comma
  deriving DecidableEq, Repr

private def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdentCont (c : Char) : Bool := c.isAlphanum || c == '_'

/-- ⚠ Fuel decreases once per character consumed, and every branch consumes at least one, so
`lexAux s.length` is always enough.

★★ **`acc` HOLDS THE TOKENS READ SO FAR, IN REVERSE.**  Every arm is a TAIL CALL, so the stack
depth is 1 whatever the line length — see the ⚠⚠⚠ note in the header for the 68,044-character
line that forced this shape.  `lex` reverses once at the end. -/
private def lexAux : Nat → List Char → List Tok → Option (List Tok)
  | 0, cs, acc => if cs.isEmpty then some acc.reverse else none
  | _, [], acc => some acc.reverse
  | f + 1, c :: rest, acc =>
    if c == ' ' then lexAux f rest acc
    else if c == '+' then lexAux f rest (Tok.plus :: acc)
    else if c == '-' then lexAux f rest (Tok.minus :: acc)
    else if c == '*' then lexAux f rest (Tok.star :: acc)
    else if c == '/' then lexAux f rest (Tok.slash :: acc)
    else if c == '%' then lexAux f rest (Tok.percent :: acc)
    else if c == '^' then lexAux f rest (Tok.caret :: acc)
    else if c == '(' then lexAux f rest (Tok.lpar :: acc)
    else if c == ')' then lexAux f rest (Tok.rpar :: acc)
    else if c == ',' then lexAux f rest (Tok.comma :: acc)
    else if c == '[' then lexAux f rest (Tok.lbrack :: acc)
    else if c == ']' then lexAux f rest (Tok.rbrack :: acc)
    else if c.isDigit then
      let ds := (c :: rest).takeWhile Char.isDigit
      let tl := (c :: rest).dropWhile Char.isDigit
      -- Every character was checked by `isDigit`. A character fold also reduces
      -- in kernel proofs, whereas String.toNat? uses opaque string iteration.
      let n := ds.foldl (fun value digit => 10 * value + (digit.toNat - '0'.toNat)) 0
      lexAux f tl (Tok.num n :: acc)
    else if isIdentStart c then
      let ds := (c :: rest).takeWhile isIdentCont
      let tl := (c :: rest).dropWhile isIdentCont
      lexAux f tl (Tok.name (String.ofList ds) :: acc)
    else none

def lex (s : String) : Option (List Tok) := lexAux (s.toList.length + 1) s.toList []

/-- Binding power and associativity of an infix operator, matching `IdxExpr.fmt`: `+`/`-` at 10 and
`*` at 20 print their right operand one level tighter (LEFT associative); `^` prints its right
operand at its OWN level and its left one tighter (RIGHT associative). -/
private def opInfo : Tok → Option (Nat × Bool × (IdxExpr → IdxExpr → IdxExpr))
  | .plus  => some (10, false, .add)
  | .minus => some (10, false, .sub)
  | .star  => some (20, false, .mul)
  | .slash => some (20, false, .div)
  | .percent => some (20, false, .mod)
  | .caret => some (30, true,  .pow)
  | _      => none

mutual

-- Structural fuel recursion keeps the same equations while making nested parsing practical
-- in kernel checks; a well-founded fuel measure expands accessibility proofs unnecessarily.

/-- Parse an expression whose operators must bind at least as tight as `minPrec`. -/
private def pExpr (fuel : Nat) (minPrec : Nat) (ts : List Tok) : Option (IdxExpr × List Tok) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match ts with
    | .num n :: rest  => pClimb f minPrec (.lit n) rest
    | .name "tablemax" :: .lpar :: .name table :: .comma :: rest =>
      match pExpr f 0 rest with
      | some (bound, .rpar :: rest') => pClimb f minPrec (.tableMax table bound) rest'
      | _ => none
    -- ★ A NAME FOLLOWED BY `[` IS A TABLE READ, not a variable.  Tested here rather than in the
    --   lexer so the index can be any expression: `tSynth[j+1]` needs the full reader inside the
    --   brackets.  A `[` with no matching `]` is a REFUSAL, never a silent variable.
    | .name s :: .lbrack :: rest =>
      match pExpr f 0 rest with
      | some (i, .rbrack :: rest') => pClimb f minPrec (.arr s i) rest'
      | _ => none
    | .name s :: rest => pClimb f minPrec (.var s) rest
    | .lpar :: rest =>
      match pExpr f 0 rest with
      | some (e, .rpar :: rest') => pClimb f minPrec e rest'
      | _ => none
    | _ => none
termination_by structural fuel

/-- Absorb trailing infix operators into `lhs` while they bind tightly enough. -/
private def pClimb (fuel : Nat) (minPrec : Nat) (lhs : IdxExpr) (ts : List Tok)
    : Option (IdxExpr × List Tok) :=
  match fuel with
  | 0 => some (lhs, ts)
  | f + 1 =>
    match ts with
    | t :: rest =>
      match opInfo t with
      | none => some (lhs, ts)
      | some (prec, rightAssoc, mk) =>
        if prec < minPrec then some (lhs, ts)
        else
          match pExpr f (if rightAssoc then prec else prec + 1) rest with
          | some (rhs, rest') => pClimb f minPrec (mk lhs rhs) rest'
          | none => none
    | [] => some (lhs, ts)
termination_by structural fuel

end

/-- Character entry point for enclosing total readers; no substring UTF8 roundtrip is needed. -/
def parseIdxChars (cs : List Char) : Option IdxExpr := do
  let ts ← lexAux (cs.length + 1) cs []
  match pExpr (4 * ts.length + 8) 0 ts with
  | some (e, []) => some e
  | _ => none

/-- **AN INDEX EXPRESSION.**  Every token must be consumed — a trailing `)` is a refusal, not a
silent truncation. -/
def parseIdx (s : String) : Option IdxExpr := parseIdxChars s.toList


end FormalRV.QParamQEC

-- reader-move control run 2026-08-24: breaking `opInfo`s `*` precedence 20 -> 5 turns
-- `QParamSys/RoundTrip.lean` RED at three pins (exit 1); restoring makes it green (exit 0).
-- The System round-trip really is what holds this reader to `IdxExpr.fmt`, and the move to
-- `QEC/Parametric/` did not disconnect it.
