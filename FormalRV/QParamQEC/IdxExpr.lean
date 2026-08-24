/-
  FormalRV.QParamQEC.IdxExpr
  ──────────────────────────
  **THE `.qec` LANGUAGE'S INDEX EXPRESSION — and it is a LEAF.**

  Owner's rule: the `.qec` language is defined in `QParamQEC/` and `QParamSpecQEC/`, nowhere else.
  `IdxExpr` is that language's index algebra, so it lives here rather than in `QEC/Parametric/`,
  where it used to sit because the QEC kernel was its first consumer.

  ## ⚠ THE FILE MOVES; THE NAMESPACE DOES NOT

  The owner's rule is about where a thing is DEFINED, and this file is that home.  The NAMESPACE
  stays `FormalRV.QEC.Parametric`, because it is a separate axis and changing it buys nothing:
  dozens of files across `QEC/`, `System/` and `Audit/` write `(lo hi : IdxExpr)` while opening only
  that namespace.  ⚠ Renaming it does not fail loudly — `autoBound` turns the unresolved `IdxExpr`
  into an IMPLICIT UNIVERSE VARIABLE and the error surfaces far away as *"field projection operates
  on types of the form `C ...`"* (measured at `RoutingContract.lean:145`).  An `export` does not
  rescue it either: it aliases the TYPE but not its CONSTRUCTORS, so `.lit` still fails
  (`SurgeryCorrect.lean:227`).

  ## ⚠ WHY THIS DOES NOT INVERT THE LAYERING

  `QEC/Kernel/Syntax.lean` uses `IdxExpr` for every field of `QECStmt` (`extract (rounds)`,
  `magic (count)`, `LFactor.patch/logical`), so the kernel must import this module.  That is a
  package pointing "up" only if this module depends on the package below it.  **It does not.**
  This file imports NOTHING — its whole content is `Nat`, `String` and itself — so the graph is

      QParamQEC.IdxExpr   (leaf, zero imports)
        ↑                    ↑
      QEC.Kernel.Syntax    QParamQEC.IdxRead / Parser / …

  and there is no cycle.  A shared expression algebra beneath both the IR and its surface is the
  ordinary shape; what would be wrong is the kernel importing the PARSER, and it does not.

  ## Why a local index expression at all

  `GExpr` (`QParam/GateLang.lean:40`) is the repo's other symbolic index type, and this one does
  NOT reuse it — because it cannot.  `scripts/check_layering.py:90` makes R2 a HARD rule: no file
  under `FormalRV/QEC/` may import `FormalRV.Shor.*`, and `GExpr` lives there.  The duplication is
  recorded rather than hidden, and `QParamQEC/OfGExpr.lean` is the one-way bridge between them.

  ⚠ `GExpr.prettyP` (GateLang.lean:71) additionally has a real precedence bug — its `.add`/`.sub`
  arms pass `false` to BOTH children, so `sub A (add t 1)` prints as `A - t + 1`, which denotes a
  different number.  `IdxExpr.fmt` below does not repeat it, and `QParamSys/RoundTrip.lean` is the
  control that holds it to that.
-/

namespace FormalRV.QEC.Parametric

/-! ## §1. Symbolic index expressions.

Named loop variables and symbolic offsets — NOT de Bruijn indices.  This is forced by the
printability requirement: `sd3[j+1]` is checkable by a human, `sd3[#0+1]` is not. -/

/-- A symbolic index: literals, named parameters/loop variables, and arithmetic. -/
inductive IdxExpr where
  | lit (n : Nat)
  | var (name : String)
  | add (a b : IdxExpr)
  | sub (a b : IdxExpr)
  | mul (a b : IdxExpr)
  | pow (a b : IdxExpr)
  /-- **A TABLE ENTRY — `name[i]`.**  ⚠ APPENDED AT THE END, never inserted mid-list: a
  mid-inductive constructor makes stale `.olean`s misread it as its neighbour and return a
  PLAUSIBLE number rather than an error.

  ★ WHY THIS IS NOT A CONVENIENCE.  A `ppmrot(pi/2^e)`'s magic count is `tSynth[e]`, and `tSynth`
  is **defined nowhere** in the `.prog`/`.qppm` corpus — it is a free array parameter, because the
  T-count of a symbolic-angle rotation depends on the SYNTHESIZER and its error budget (which is
  why `synthEps` travels beside it).  It is DATA, not a formula.

  ⚠ `LowerRotN.rotAncN` gives `e − 2` at depth `e ≥ 4` and it is tempting to read that as the
  closed form this constructor could be avoided by.  It is NOT — that is the count for the exact
  adaptive cascade only. -/
  | arr (name : String) (i : IdxExpr)
  /-- **TRUNCATING DIVISION** and **REMAINDER** — `Nat`'s, so `x / 0 = 0` and `x % 0 = x`.

  ★ ADDED FOR A PREDICATE, NOT AN INDEX.  `GPred.testBit c n` IS `(c / 2^n) % 2 = 1` — that is
  pinned as `testBit_is_shift_mod` (`QParamSpec/Parser.lean:1045`), not a modelling choice.  And a
  bit test is not an exotic corner: **`bit i of a` IS the Deutsch–Jozsa oracle**, so without these
  the entire DJ family is unlowerable.

  ⚠ A corpus census that scans INDEX POSITIONS will report `div`/`mod` as confined to one file.
  That is what happened here, and it was wrong: `testBit` is a PREDICATE CONSTRUCTOR, neither an
  index nor an operand, so an index-position sweep looks straight past it. -/
  | div (a b : IdxExpr)
  | mod (a b : IdxExpr)
  deriving DecidableEq, Repr, Inhabited

namespace IdxExpr

/-- Tables an index expression may read.  ★ The QEC layer's own copy of `GExpr`'s `ArrEnv`
(`QParam/GateLang.lean:34`), which it cannot import: `check_layering.py` R2 forbids any file under
`FormalRV/QEC/` from importing `FormalRV.Shor.*`.  The duplication is two lines and is recorded
here rather than hidden. -/
abbrev IdxArrEnv : Type := List (String × (Nat → Nat))

/-- Instantiate the parameters.  Truncated subtraction, matching `Nat`.

⚠ `aenv` is DEFAULTED, copying `GExpr.eval (env) (aenv : ArrEnv := [])` verbatim.  That default is
what keeps this change small: every existing call site — and there are many — compiles unchanged,
and only the exhaustive `match`es on `IdxExpr` need a new arm.

⚠ An unbound table reads `0`, exactly as an unbound `var` does.  That is a silent default and the
reason `witness` must declare every table a file mentions; the parser is what refuses the gap, not
this function. -/
def eval (env : String → Nat) (aenv : IdxArrEnv := []) : IdxExpr → Nat
  | .lit n => n
  | .var s => env s
  | .add a b => eval env aenv a + eval env aenv b
  | .sub a b => eval env aenv a - eval env aenv b
  | .mul a b => eval env aenv a * eval env aenv b
  | .pow a b => eval env aenv a ^ eval env aenv b
  | .arr nm i => (((aenv.find? (fun p => p.1 == nm)).map Prod.snd).getD (fun _ => 0)) (eval env aenv i)
  | .div a b => eval env aenv a / eval env aenv b
  | .mod a b => eval env aenv a % eval env aenv b

/-- Parenthesise when the context binds tighter than the operator. -/
def wrapP (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

/-- **PRECEDENCE-AWARE INFIX PRINTER.**  `prec` is the binding power of the CONTEXT.  Left
operands print at the operator's own level (left associativity), right operands one level tighter,
so `A - (t+1)` keeps its parentheses and `A - t + 1` does not gain any. -/
def fmt (prec : Nat) : IdxExpr → String
  | .lit n => toString n
  | .var s => s
  | .add a b => wrapP (prec > 10) (fmt 10 a ++ " + " ++ fmt 11 b)
  | .sub a b => wrapP (prec > 10) (fmt 10 a ++ " - " ++ fmt 11 b)
  | .mul a b => wrapP (prec > 20) (fmt 20 a ++ "*" ++ fmt 21 b)
  | .pow a b => wrapP (prec > 30) (fmt 31 a ++ "^" ++ fmt 30 b)
  -- ★ A table read binds tighter than every operator and needs no parentheses of its own: the
  --   brackets ARE the delimiter.  Printed at prec 0 INSIDE them, so `tSynth[j+1]` keeps its `+`.
  | .arr nm i => nm ++ "[" ++ fmt 0 i ++ "]"
  -- `/` and `%` bind exactly as `*` does (level 20, LEFT associative), matching every
  -- conventional reading of `a / b * c`.  The reader's `opInfo` carries the same table.
  | .div a b => wrapP (prec > 20) (fmt 20 a ++ "/" ++ fmt 21 b)
  | .mod a b => wrapP (prec > 20) (fmt 20 a ++ "%" ++ fmt 21 b)

/-- Top-level rendering. -/
def pretty (e : IdxExpr) : String := fmt 0 e

end IdxExpr

end FormalRV.QEC.Parametric
