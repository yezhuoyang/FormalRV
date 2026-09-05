/-
  FormalRV.QParamSpec.QParamExpr — **`FormalRV/QParamSpec/QParam/00_GRAMMAR.md` §1's NUMERIC TOWER AND §2's LOGIC, AS DATA.**

  ## WHY THIS TYPE EXISTS, AND WHY IT IS NOT A SECOND RAIL

  Owner, 2026-08-20: *"You cannot define any proof obligation in Lean.  All proof obligations are
  parsed from `QParamSpec/*.prog`."*  Every obligation in `FormalRV/QParamSpec/*.lean` is currently a Lean
  `def` because the language that would carry it does not exist.  This file is the first layer of
  that language.

  ⚠⚠ **`GExpr` COULD NOT BE EXTENDED TO DO THIS — IT IS WRONG-SORTED, AND WRONGLY IN THE EXACT WAY
  §1 EXISTS TO PREVENT.**  `GExpr.eval` returns `Nat`, so `.sub` is ℕ-monus and `.div` is floor.
  §1 says:

  > **ℕ ⊆ ℤ ⊆ ℝ ⊆ ℂ.**  Every operator below is **exact**.  ⚠⚠ There is no truncated subtraction
  > and no silent floor division anywhere in this language.  That decision kills an entire defect
  > class: the previous grammar reused `-` for Nat-monus and `/` for floor division, which silently
  > turned `ω(0−n, N)` into `ω(0,N) = 1` (six false phase claims) and collapsed `1 − 3/2^τ` to the
  > constant `1`.

  So `-` and `/` in `GExpr` already MEAN the two things the grammar forbids, and `//` — the floor
  operator the grammar does define — has no constructor at all.  Adding constructors cannot fix
  that; the existing two would have to change meaning.  Hence a new type.

  ★ **THIS IS A REPLACEMENT IN PROGRESS, NOT A SIBLING.**  `GExpr` remains the PROGRAM
  sublanguage's wire arithmetic (§9.3: a spec function *"may not appear in a program body"*), where
  ℕ is the right sort and indices are what is being computed.  `SExpr` is the SPEC sublanguage.
  The two are different languages in the grammar itself, which is why this is not the fork the
  one-rail rule forbids — but `FormalRV/QParamSpec/Core/SpecAst.lean`'s `SProp`, which is a spec type built on
  `GExpr`, IS superseded by `SProp'` below and must be retired once the parser reaches it.  Until
  then nothing in the spec column consumes this file, and that is deliberate: a half-migrated spec
  language with two live interpreters would be exactly the two-rail failure.

  ## THE ONE SEMANTICS

  `SExpr.eval : Ctx → SExpr → ℂ`.  ℂ because §1's tower tops out there (`ω(k,N)`, `ι`), and
  because a single result sort is what keeps this ONE interpreter rather than four.  Integer- and
  real-valued fragments are recovered by `.re`; the grammar's own comparisons are on
  integer-valued expressions, and `SProp'.holds` reads `.re` for exactly that reason.

  ⚠ `Π` and `Σ` bind a variable, so the context grows under them — the same shape
  `SProp.holds` already uses for `allLt`/`exLt`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Lean.Elab.Command

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec

open Complex

/-! ## §0 CONTEXTS

Three binder classes reach an expression, and they are kept apart because the grammar keeps them
apart (§4 "THE FIVE BINDERS"):
* `vars` — `params`, loop variables, and the variables `Σ`/`Π`/`∀`/`∃` bind.  ℂ-valued.
* `arrs` — array-valued parameters (`P[k]`, `w[j]`), the GE2021 window widths.
* `amps` — the DECLARED amplitude families (`amps α`), quantified by `∀α .`. -/

/-- A spec-language evaluation context. -/
structure Ctx where
  vars : List (String × ℂ) := []
  arrs : List (String × (ℕ → ℂ)) := []
  amps : List (String × (ℕ → ℂ)) := []
  /-- ★ The register contents a BAND READ decodes.  ⚠ Wires and record slots share ONE index
      space, so this single function serves both `q[…]` and `c[…]` — the repo's own convention.
      Defaulting to all-`false` is the honest neutral: a band read against an unsupplied register
      is `0`, and a caller that means something else must supply it. -/
  regs : ℕ → Bool := fun _ => false
  /-- ★★★ **THE RECORD BASE — THE PROGRAM'S DECLARED QUBIT WIDTH.**  `c[j]` is wire `rbase + j`.

  ⚠⚠ AN EARLIER REVISION COMPUTED THIS AS `toN (lookupVar "rec")`, i.e. it GUESSED that the record
  base is whatever variable is called `rec`.  That is FALSE of the very first lane that has one:
  `FormalRV/Examples/DJ/DJ.prog` declares `program[q: rec + n, c: n]`, so DJ's records start at
  `rec + n` and `FormalRV/QParamSpec/DJ.lean:170` says so outright (`djRecBase := djRec + djN`, with a
  standing warning to "use `djRecBase`, never `djRec`, wherever a WIRE is meant").  Under the guess,
  DJ's `c[0,n)` named wires `[rec, rec+n)` — the PADDING band, not the records.

  ★ It is now a FIELD, fed from the `q:` expression of the unit's own declaration line, which
  `SpecBlock.qWidth` parses.  The base comes from the `.prog` file, not from a naming convention
  and not from a lane's Lean code. -/
  rbase : ℕ := 0
  deriving Inhabited

namespace Ctx

def lookupVar (c : Ctx) (s : String) : ℂ :=
  ((c.vars.find? (fun p => p.1 == s)).map (·.2)).getD 0

def lookupArr (c : Ctx) (s : String) : ℕ → ℂ :=
  ((c.arrs.find? (fun p => p.1 == s)).map (·.2)).getD (fun _ => 0)

def lookupAmp (c : Ctx) (s : String) : ℕ → ℂ :=
  ((c.amps.find? (fun p => p.1 == s)).map (·.2)).getD (fun _ => 0)

/-- Bind a variable, shadowing. -/
def withVar (c : Ctx) (s : String) (v : ℂ) : Ctx := { c with vars := (s, v) :: c.vars }

end Ctx

/-- ★ ℂ → ℤ, the way every integer-valued position in the grammar reads its argument.
    ⚠ `Int.floor` of the REAL PART.  A genuinely non-integral value in an integer position is a
    spec bug, and `floor` is what the grammar's own `floor e` leaf does — so this is not a silent
    coercion invented here, it is §1's integer leaf applied at the boundary. -/
noncomputable def toI (z : ℂ) : ℤ := ⌊z.re⌋

/-- …and ℂ → ℕ, for the positions that index a band or an array. -/
noncomputable def toN (z : ℂ) : ℕ := (toI z).toNat

/-- ★★ **A LITERAL SURVIVES THE ℂ BOUNDARY.**  Without this `toI (evalF … (.lit 0))` is opaque, so
    a parsed clause `0 < n` reaches `omega` as `⟨opaque⟩ < ⟨opaque⟩` and closes nothing.  The
    legacy interpreter had no such step because `GExpr.eval (.lit n)` IS the ℕ literal. -/
@[simp] theorem toI_natCast (n : ℕ) : toI ((n : ℂ)) = (n : ℤ) := by
  simp [toI]

/-! ## §1 COMPARISONS — `00_GRAMMAR.md` §2, non-associative -/

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- ★★★ **A COMPARISON IS A `Prop`, AND AN INTEGER ONE.**

⚠⚠ THIS IS WHAT LETS THE ONE INTERPRETER REPLACE THE LEGACY `SProp.holdsIn` RATHER THAN SIT BESIDE
IT.  A `.cmp` arm that produced `someBool = true` over ℂ would be logically fine and practically
useless: every lane's precondition is destructured and closed by `omega`, and `omega` cannot see
through a `Bool` equation or through ℂ.  The legacy interpreter produced a genuine ℕ inequality,
which is exactly why its pins are `Iff.rfl` and its consumers work.

★ AND IT IS NOT A SECOND EVALUATOR.  `evalF` remains the ONE expression semantics; `toI` is the
same boundary projection already used for band indices, loop bounds and array subscripts.  §2's
comparisons are on integer-valued expressions — the grammar says so, and the corpus agrees: all
90 `requires` lines contain ZERO real or complex leaves. -/
-- ⚠ `@[reducible]`, and that is not cosmetic: `omega` unfolds only reducible definitions, so a
-- plain `def` here leaves every parsed clause opaque to the tactic that closes it everywhere.
@[reducible] def CmpOp.rel : CmpOp → ℤ → ℤ → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => b < a
  | .ge, a, b => b ≤ a

/-- ★★★ **THE SAME OPERATORS, AT THE REAL SORT.**  `00_GRAMMAR.md` §3 is SORT-STRATIFIED: a
comparison means the same thing at ℕ, ℤ and ℝ.  `CmpOp.rel` floors to ℤ, which is right for an
index or a width and CATASTROPHIC for a PROBABILITY.

⚠⚠ **WHY THIS EXISTS — A VACUITY I INTRODUCED AND THEN CAUGHT.**  `outcomesHolds` used to compare
`toI (bandReadsProb …)` against `toI (…)`, i.e. `⌊p⌋` against `⌊q⌋`.  Every probability strictly
below `1` floors to `0`, so Grover's `outcomes Pr[c[0,n) = s] = groverProb(n,k)` would have read
`0 = 0` — TRUE of any program whatsoever, including one that never touches the record band.
`outcomes_floored_was_vacuous` in `QParamMeaning.lean` is the compiled proof of that. -/
@[reducible] def CmpOp.relR : CmpOp → ℝ → ℝ → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => b < a
  | .ge, a, b => b ≤ a

/-- Which index space a band names — `q` (qubits) or `c` (the classical register). -/
inductive Space where | q | c
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-! ## §2 THE EXPRESSION TOWER — `00_GRAMMAR.md` §1, one constructor per row -/

/-- `QParamSpec` expressions.  ⚠ Every operator is EXACT; the only rounding in the language is at the
    three integer leaves and at `//`, `%`, `>>`, each of which is a SEPARATE constructor from its
    exact counterpart. -/
inductive SExpr where
  /-- a `params` entry, a loop variable, or a `Σ`/`Π`/`∀`/`∃`-bound variable -/
  | var   (s : String)
  /-- a natural literal -/
  | lit   (n : ℕ)
  /-- unary negation — §1 row 2.  Negatives are ordinary values. -/
  | neg   (a : SExpr)
  | add   (a b : SExpr)
  /-- ★ TRUE subtraction.  Not monus.  This is the row `GExpr` gets wrong. -/
  | sub   (a b : SExpr)
  | mul   (a b : SExpr)
  /-- ★ EXACT division, result in ℝ/ℂ.  Not floor.  The other row `GExpr` gets wrong. -/
  | div   (a b : SExpr)
  /-- `//` — floor division `⌊a/b⌋`, result ℤ. -/
  | fdiv  (a b : SExpr)
  /-- `%` — modulus `a - b·(a//b)`. -/
  | mod   (a b : SExpr)
  /-- `^`, right-associative. -/
  | pow   (a b : SExpr)
  /-- `a >> k ≡ a // 2^k`. -/
  | shr   (a b : SExpr)
  | max   (a b : SExpr)
  | min   (a b : SExpr)
  /-- `⊕` on `0`/`1`-valued expressions — §2. -/
  | xor   (a b : SExpr)
  /-- `Σ v < e . body` — bounded sum, §2. -/
  | sum   (v : String) (bound body : SExpr)
  /-- `Π v < e . body` — bounded product, §2. -/
  | prod  (v : String) (bound body : SExpr)
  /-- the REAL leaves — §1: `sqrt` `log2` `exp` `sin` `cos`. -/
  | sqrt  (a : SExpr)
  | log2  (a : SExpr)
  | exp   (a : SExpr)
  | sin   (a : SExpr)
  | cos   (a : SExpr)
  /-- `pi` -/
  | pi
  /-- the INTEGER leaves — §1: `isqrt` `ilog2` `floor`.  ⚠ DISTINCT symbols from the real ones;
      Shor's success bound divides by the INTEGER floor log and writing `log2` there is a false
      statement that reads correctly. -/
  | isqrt (a : SExpr)
  | ilog2 (a : SExpr)
  | floorE (a : SExpr)
  /-- `ω(k, N) = exp(2πi·k/N)`, root of unity. -/
  | omega (k n : SExpr)
  /-- `ι` — the imaginary unit.  ⚠ NOT `i`, which is an ordinary identifier and a loop variable in
      118 loops. -/
  | iota
  /-- an array-valued parameter, `P[k]`. -/
  | idx   (name : String) (i : SExpr)
  /-- an amplitude application, `α(e)`. -/
  | amp   (name : String) (i : SExpr)
  /-- a `define` call, `f(e₁, …, eₙ)`. -/
  | app   (f : String) (args : List SExpr)
  /-- ★★ a FUNCTION-VALUED `define`, applied: `f(e₁, …, eₙ)(x)`.
      `20_Grover.prog:19` writes `define grvMark(s, α)(x) = α(x) - 2 * grvDelta(x, s) * α(s)`,
      and `{{ Σ x < 2^n . grvMark(s, α)(x) * (…) }}` applies it.  ⚠ The second parameter list is
      NOT sugar for a longer first one: the corpus passes an AMPLITUDE FAMILY in the first list and
      an INDEX in the second, so flattening them would put an amplitude where an index is read. -/
  | appFun (f : String) (args : List SExpr) (x : SExpr)
  /-- ★★ **A BAND, READ AS A VALUE** — `c[lo, hi)` / `c[lo, hi : s)` / `c[e]` in an EXPRESSION
      position, LSB-first (§6).  `70_Gidney2025` writes
      `c[mBase, mBase + stride*width : stride) = mr` inside a `requires`, so a band is not only a
      writer target; it is also a number.

      ⚠ THE THREE EXPRESSIONS ARE INLINE RATHER THAN A `Band` FIELD, AND THAT IS DELIBERATE.
      `Band` mentions `SExpr`, so an `SExpr` node carrying a `Band` makes the two types MUTUALLY
      RECURSIVE — and every exhaustive `SExpr` recursion would then have to become a mutual block.
      That is exactly the reasoning `GExpr.ifLt`'s docstring already gives for choosing `ifLt` over
      `ite (p : GPred)`, so the same call is made here for the same reason.
      `stride` is `lit 1` for a contiguous band; a single wire `c[e]` is `lo = e`, `hi = e+1`. -/
  | bandRead (sp : Space) (lo hi stride : SExpr)
  /-- `if l ⋈ r then a else b`.  ⚠ A COMPARISON, not a full `SProp'` — the corpus uses only
      `=`, `≠`, `≤` in this position, and a predicate-indexed conditional would make `SExpr` and
      `SProp'` MUTUALLY RECURSIVE, which is the trap `GExpr.ifLt`'s docstring already records. -/
  | iteCmp (op : CmpOp) (l r : SExpr) (a b : SExpr)
  deriving Repr, Inhabited, Lean.ToExpr

/-- Capture-free enough for its ONE use: rewriting a recursive `define`'s step case from the
    binder `k` (meaning "the predecessor") to `k - 1` (meaning "the argument minus one").
    ⚠ `sum`/`prod` SHADOW their binder, so substitution stops there — without that guard,
    `Σ k < n . f(k)` inside a step case whose recursion variable is also `k` would be rewritten
    under the binder and silently change meaning. -/
def SExpr.subst : Nat → String → SExpr → SExpr → SExpr
  | 0, _, _, e => e
  | fuel+1, v, r, e => go fuel v r e
where
  go (fuel : Nat) (v : String) (r : SExpr) : SExpr → SExpr
  | .var s        => if s == v then r else .var s
  | .lit n        => .lit n
  | .neg a        => .neg (go fuel v r a)
  | .add a b      => .add (go fuel v r a) (go fuel v r b)
  | .sub a b      => .sub (go fuel v r a) (go fuel v r b)
  | .mul a b      => .mul (go fuel v r a) (go fuel v r b)
  | .div a b      => .div (go fuel v r a) (go fuel v r b)
  | .fdiv a b     => .fdiv (go fuel v r a) (go fuel v r b)
  | .mod a b      => .mod (go fuel v r a) (go fuel v r b)
  | .pow a b      => .pow (go fuel v r a) (go fuel v r b)
  | .shr a b      => .shr (go fuel v r a) (go fuel v r b)
  | .max a b      => .max (go fuel v r a) (go fuel v r b)
  | .min a b      => .min (go fuel v r a) (go fuel v r b)
  | .xor a b      => .xor (go fuel v r a) (go fuel v r b)
  | .sum w bd bo  => if w == v then .sum w (go fuel v r bd) bo
                     else .sum w (go fuel v r bd) (go fuel v r bo)
  | .prod w bd bo => if w == v then .prod w (go fuel v r bd) bo
                     else .prod w (go fuel v r bd) (go fuel v r bo)
  | .sqrt a       => .sqrt (go fuel v r a)
  | .log2 a       => .log2 (go fuel v r a)
  | .exp a        => .exp (go fuel v r a)
  | .sin a        => .sin (go fuel v r a)
  | .cos a        => .cos (go fuel v r a)
  | .pi           => .pi
  | .isqrt a      => .isqrt (go fuel v r a)
  | .ilog2 a      => .ilog2 (go fuel v r a)
  | .floorE a     => .floorE (go fuel v r a)
  | .omega k n    => .omega (go fuel v r k) (go fuel v r n)
  | .iota         => .iota
  | .idx nm i     => .idx nm (go fuel v r i)
  | .amp nm i     => .amp nm (go fuel v r i)
  -- ⚠ via `substList`, NOT `as.map (·.subst …)`: inside a lambda the termination checker cannot
  -- see that the elements come from `as`, so the map form fails to show structural recursion.
  | .app f as     => .app f (as.map (go fuel v r))
  | .appFun f as x => .appFun f (as.map (go fuel v r)) (go fuel v r x)
  | .bandRead sp lo hi st => .bandRead sp (go fuel v r lo) (go fuel v r hi) (go fuel v r st)
  | .iteCmp op l rr a b =>
      .iteCmp op (go fuel v r l) (go fuel v r rr) (go fuel v r a) (go fuel v r b)


/-! ## §3 LOGIC — `00_GRAMMAR.md` §2 -/

/-- `QParamSpec` propositions.  ⚠ Supersedes `FormalRV/QParamSpec/Core/SpecAst.lean`'s `SProp`, which is the same
    shape over the wrong-sorted `GExpr` and has no `∀α`. -/
inductive SProp' where
  | tt | ff
  | cmp   (op : CmpOp) (l r : SExpr)
  | not   (p : SProp')
  | and   (l r : SProp')
  | or    (l r : SProp')
  | imp   (l r : SProp')
  | iff   (l r : SProp')
  /-- `∀ v < e . P` — bounded. -/
  | allLt (v : String) (bound : SExpr) (body : SProp')
  /-- `∃ v < e . P` — bounded. -/
  | exLt  (v : String) (bound : SExpr) (body : SProp')
  /-- ★ `∀α . P` — a quantifier over a DECLARED amplitude family (§4).  This is the binder class
      `SProp` had no way to express, and it is why five `QParamSpec` files declare `amps α`. -/
  | allAmp (a : String) (body : SProp')
  -- ⚠ THERE IS NO `papp` CONSTRUCTOR, AND ITS ABSENCE IS LOAD-BEARING.
  -- A proposition-valued `define` (`Order`, `BasicSetting`, … — 8 in the corpus, none recursive)
  -- is EXPANDED BY THE PARSER at each call site, exactly as §5's numeric `define` is.  An
  -- interpreter arm for it would have to look the body up and recurse into it, which makes
  -- `holds` WELL-FOUNDED rather than structural — and a well-founded `holds` does not reduce
  -- definitionally, so `obtain ⟨h₁,…,h₅⟩ := hw` fails on every parsed precondition and every
  -- `_eq` pin stops being `Iff.rfl`.  Measured, not guessed: that is exactly what happened.
  deriving Repr, Inhabited, Lean.ToExpr

/-- Substitute an expression for a variable inside a proposition — what parser-side expansion of
    a proposition-valued `define` needs.  ⚠ `allLt`/`exLt` SHADOW their binder, so substitution
    stops at a rebinding, the same guard `SExpr.subst` carries. -/
def SProp'.subst (fuel : Nat) (v : String) (r : SExpr) : SProp' → SProp'
  | .tt            => .tt
  | .ff            => .ff
  | .cmp op l rr   => .cmp op (SExpr.subst fuel v r l) (SExpr.subst fuel v r rr)
  | .not p         => .not (p.subst fuel v r)
  | .and l rr      => .and (l.subst fuel v r) (rr.subst fuel v r)
  | .or  l rr      => .or  (l.subst fuel v r) (rr.subst fuel v r)
  | .imp l rr      => .imp (l.subst fuel v r) (rr.subst fuel v r)
  | .iff l rr      => .iff (l.subst fuel v r) (rr.subst fuel v r)
  | .allLt w bd bo => if w == v then .allLt w (SExpr.subst fuel v r bd) bo
                      else .allLt w (SExpr.subst fuel v r bd) (bo.subst fuel v r)
  | .exLt w bd bo  => if w == v then .exLt w (SExpr.subst fuel v r bd) bo
                      else .exLt w (SExpr.subst fuel v r bd) (bo.subst fuel v r)
  | .allAmp a bo   => .allAmp a (bo.subst fuel v r)

/-! ## §4 ★★★ THE ONE INTERPRETER

⚠ `SExpr.eval` and `SProp'.holds` are the ONLY functions out of these types.  There is no
`evalNat`, no `holdsAt`, no per-lane unfolding set — the mistake `SpecAst.lean` §0.1's rule 0
already forbids for `SProp`, restated here because this type is new and the rule must arrive with
it rather than after it. -/

/-- A `define`'s two parameter lists and its body (§5).  `second` is empty for the ordinary form
    and holds the trailing binder for a FUNCTION-VALUED define (`grvMark(s, α)(x)`).

    ⚠ RECURSIVE `define`s exist — 26 of them in the corpus, e.g. `zeroBits(0,s)` /
    `zeroBits(k+1,s)` — so evaluation is FUEL-BOUNDED rather than structural.  Fuel exhaustion
    yields `0`, never a stuck term.

    ⚠⚠ **`Lean.ToExpr` IS LOAD-BEARING, NOT CONVENIENCE.**  Without it a `DefEnv` cannot be
    REFLECTED into a Lean constant, and a `DefEnv` that cannot be reflected is a `DefEnv` that never
    leaves the parser.  That was the state of this tree until 2026-08-21: `parseSpecFile` computed
    the value-level environment and then DISCARDED it, every consumer passed `de := []`, and
    `SExpr.evalF`'s `.app` arm returned `0` for every user-declared function — silently.  A parsed
    `outcomes Pr[ c[0,n) = s ] = groverProb(n,k)` therefore MEANT `Pr[…] = 0`. -/
structure Defn where
  params : List String
  second : List String := []
  body   : SExpr
  deriving Inhabited, Lean.ToExpr

abbrev DefEnv := List (String × Defn)

mutual

/-- Evaluate an expression to ℂ. -/
noncomputable def SExpr.evalF (de : DefEnv) : ℕ → Ctx → SExpr → ℂ
  | _,      c, .var s        => c.lookupVar s
  | _,      _, .lit n        => (n : ℂ)
  | f,      c, .neg a        => -(SExpr.evalF de f c a)
  | f,      c, .add a b      => SExpr.evalF de f c a + SExpr.evalF de f c b
  | f,      c, .sub a b      => SExpr.evalF de f c a - SExpr.evalF de f c b
  | f,      c, .mul a b      => SExpr.evalF de f c a * SExpr.evalF de f c b
  | f,      c, .div a b      => SExpr.evalF de f c a / SExpr.evalF de f c b
  | f,      c, .fdiv a b     =>
      let x := toI (SExpr.evalF de f c a); let y := toI (SExpr.evalF de f c b)
      if y = 0 then 0 else ((Int.fdiv x y : ℤ) : ℂ)
  | f,      c, .mod a b      =>
      let x := toI (SExpr.evalF de f c a); let y := toI (SExpr.evalF de f c b)
      if y = 0 then 0 else ((Int.emod x y : ℤ) : ℂ)
  | f,      c, .pow a b      =>
      let e := toI (SExpr.evalF de f c b)
      (SExpr.evalF de f c a) ^ e
  | f,      c, .shr a b      =>
      let x := toI (SExpr.evalF de f c a); let k := toN (SExpr.evalF de f c b)
      ((Int.fdiv x (2 ^ k) : ℤ) : ℂ)
  | f,      c, .max a b      =>
      let x := SExpr.evalF de f c a; let y := SExpr.evalF de f c b
      if x.re ≤ y.re then y else x
  | f,      c, .min a b      =>
      let x := SExpr.evalF de f c a; let y := SExpr.evalF de f c b
      if x.re ≤ y.re then x else y
  | f,      c, .xor a b      =>
      let x := toN (SExpr.evalF de f c a); let y := toN (SExpr.evalF de f c b)
      ((Nat.xor x y : ℕ) : ℂ)
  | f,      c, .sum v bd bo  =>
      let n := toN (SExpr.evalF de f c bd)
      (List.range n).foldl (fun acc k => acc + SExpr.evalF de f (c.withVar v (k : ℂ)) bo) 0
  | f,      c, .prod v bd bo =>
      let n := toN (SExpr.evalF de f c bd)
      (List.range n).foldl (fun acc k => acc * SExpr.evalF de f (c.withVar v (k : ℂ)) bo) 1
  | f,      c, .sqrt a       => (Real.sqrt (SExpr.evalF de f c a).re : ℂ)
  | f,      c, .log2 a       => (Real.logb 2 (SExpr.evalF de f c a).re : ℂ)
  | f,      c, .exp a        => (Real.exp (SExpr.evalF de f c a).re : ℂ)
  | f,      c, .sin a        => (Real.sin (SExpr.evalF de f c a).re : ℂ)
  | f,      c, .cos a        => (Real.cos (SExpr.evalF de f c a).re : ℂ)
  | _,      _, .pi           => (Real.pi : ℂ)
  | f,      c, .isqrt a      => ((Nat.sqrt (toN (SExpr.evalF de f c a)) : ℕ) : ℂ)
  | f,      c, .ilog2 a      => ((Nat.log 2 (toN (SExpr.evalF de f c a)) : ℕ) : ℂ)
  | f,      c, .floorE a     => ((toI (SExpr.evalF de f c a) : ℤ) : ℂ)
  | f,      c, .omega k n    =>
      let kk := SExpr.evalF de f c k; let nn := SExpr.evalF de f c n
      if nn = 0 then 1 else Complex.exp (2 * (Real.pi : ℂ) * Complex.I * kk / nn)
  | _,      _, .iota         => Complex.I
  | f,      c, .idx nm i     => c.lookupArr nm (toN (SExpr.evalF de f c i))
  | f,      c, .amp nm i     => c.lookupAmp nm (toN (SExpr.evalF de f c i))
  | f,      c, .bandRead _ lo hi st =>
      -- LSB-first: bit `j` sits at `lo + st*j` (§6, and the strided rule is the same rule)
      let a := toN (SExpr.evalF de f c lo)
      let b := toN (SExpr.evalF de f c hi)
      let stv := toN (SExpr.evalF de f c st)
      if stv == 0 then 0 else
        (((List.range ((b - a + stv - 1) / stv)).foldl
          (fun acc j => acc + (if c.regs (a + stv * j) then 2 ^ j else 0)) 0 : Nat) : ℂ)
  | f,      c, .iteCmp op l r a b =>
      if cmpHolds op (SExpr.evalF de f c l) (SExpr.evalF de f c r)
      then SExpr.evalF de f c a else SExpr.evalF de f c b
  -- ⚠ THE ONLY FUEL-CONSUMING ARM.  A `define` may be recursive, so this is where divergence
  -- would live if it lived anywhere; at zero fuel the call yields `0` rather than getting stuck.
  | 0,      _, .app _ _      => 0
  | (f+1),  c, .app nm args  =>
      match de.find? (fun p => p.1 == nm) with
      | none => 0
      | some (_, d) =>
          let vals := args.map (fun a => SExpr.evalF de f c a)
          let c' : Ctx := { c with vars := (d.params.zip vals) ++ c.vars }
          SExpr.evalF de f c' d.body
  | 0,      _, .appFun _ _ _ => 0
  | (f+1),  c, .appFun nm args x =>
      match de.find? (fun p => p.1 == nm) with
      | none => 0
      | some (_, d) =>
          let vals := args.map (fun a => SExpr.evalF de f c a)
          let xv   := SExpr.evalF de f c x
          -- ⚠ an amplitude argument arrives as a NAME in `args`; binding it as a plain value
          -- would lose the family.  The corpus only ever passes a declared `amps` name, so the
          -- binding below carries it through `vars` and `Ctx.lookupAmp` still finds the family
          -- under its own name in `c.amps`.
          let c' : Ctx := { c with vars := (d.second.zip [xv]) ++ (d.params.zip vals) ++ c.vars }
          SExpr.evalF de f c' d.body

/-- The six comparisons, on real parts — §2 is explicit that they are non-associative and the
    corpus only ever compares integer-valued expressions. -/
noncomputable def cmpHolds : CmpOp → ℂ → ℂ → Bool
  | .eq, x, y => decide (x = y)
  | .ne, x, y => decide (x ≠ y)
  | .lt, x, y => decide (x.re < y.re)
  | .le, x, y => decide (x.re ≤ y.re)
  | .gt, x, y => decide (y.re < x.re)
  | .ge, x, y => decide (y.re ≤ x.re)

end

/-- Proposition-valued `define`s: name ↦ (parameter names, body).  ⚠ SEPARATE from `DefEnv`
    because the two have different result sorts; a single environment would need a sum body and
    would let a numeric call land in a proposition position without the parser noticing. -/
abbrev PDefEnv := List (String × (List String × SProp'))

/-- ★ **THE ONE FUNCTION FROM `SProp'` TO `Prop`.**  There is no second one.

⚠ `fuel` is the recursion measure, not decoration: `.papp` may call a RECURSIVE prop-valued
`define`, so the structural argument alone does not decrease.  At zero fuel a `.papp` is `False` —
the safe direction, since a precondition that cannot be unfolded must not be assumable. -/
noncomputable def SProp'.holds (de : DefEnv) (fuel : ℕ) : Ctx → SProp' → Prop
  | _, .tt            => True
  | _, .ff            => False
  -- ★ a genuine ℤ `Prop`, not a `Bool` equation — see `CmpOp.rel`.
  | c, .cmp op l r    =>
      CmpOp.rel op (toI (SExpr.evalF de fuel c l)) (toI (SExpr.evalF de fuel c r))
  | c, .not p         => ¬ SProp'.holds de fuel c p
  | c, .and l r       => SProp'.holds de fuel c l ∧ SProp'.holds de fuel c r
  | c, .or  l r       => SProp'.holds de fuel c l ∨ SProp'.holds de fuel c r
  | c, .imp l r       => SProp'.holds de fuel c l → SProp'.holds de fuel c r
  | c, .iff l r       => SProp'.holds de fuel c l ↔ SProp'.holds de fuel c r
  | c, .allLt v bd bo =>
      ∀ k : ℕ, k < toN (SExpr.evalF de fuel c bd) →
        SProp'.holds de fuel (c.withVar v (k : ℂ)) bo
  | c, .exLt v bd bo  =>
      ∃ k : ℕ, k < toN (SExpr.evalF de fuel c bd) ∧
        SProp'.holds de fuel (c.withVar v (k : ℂ)) bo
  | c, .allAmp a bo   =>
      ∀ f : ℕ → ℂ, SProp'.holds de fuel { c with amps := (a, f) :: c.amps } bo

/-! ## §4a ★★★★★★ THE GUARD A `requires` PUTS ON THE BLOCK'S OTHER COLUMNS

⚠⚠ **WHY THE ANTECEDENT AND NOT THE WHOLE `requires`.**  `50_Shor.prog`'s `spec shor` opens
`∀ r < N .` and its `requires` is `BasicSetting(a,r,N,m,bits) → …` — an IMPLICATION, because the
2026-08-25 repair (`ProgramRow` §11) moved `BasicSetting` into the antecedent to stop `pre` being
unsatisfiable.  That repair is correct for `pre`, and it makes `requires` USELESS as a guard: at a
`j` that is NOT the order, the antecedent is false, so `holds (imp ant cons)` is TRUE.  Guarding a
column on `requires` itself therefore admits every `j` and constrains nothing.

★ THE ANTECEDENT IS THE GUARD.  `∀ r < N . P(r) → Q` means "for every `r` that satisfies `P`", and
`P` is exactly what the other columns may assume about `r`.  A block whose `requires` is not an
implication guards on `.tt`, so nothing already stated changes shape. -/

/-- The hypothesis a block's `requires` grants its other columns at each binder instance. -/
def SProp'.guard : SProp' → SProp'
  | .imp l _ => l
  | _        => .tt

/-- ★ a non-implication `requires` guards on `tt` — the columns of every block that does not use
    the antecedent idiom are unaffected. -/
theorem SProp'.guard_of_not_imp (p : SProp') (h : ∀ l r, p ≠ .imp l r) : p.guard = .tt := by
  cases p <;> simp [SProp'.guard] at * <;> exact absurd rfl (h _ _)

/-! ## §4b THE `c`-BANDS A PREDICATE READS

`Pr[ rFound(c[0,m), m, r, a, N) ]` is an EVENT, not a band read: the band is an ARGUMENT.  To give
it a characteristic projector we must know which record bits the event depends on, so we collect
them syntactically.  ⚠ `.q` reads are deliberately NOT collected — an event ranges over CLASSICAL
outcomes; a `q` band inside a predicate is a different (and currently unused) animal. -/

/-- The `(lo, hi)` of every `c`-space `bandRead` in an expression. -/
def SExpr.cBands : SExpr → List (SExpr × SExpr)
  | .bandRead sp lo hi _ => if sp == .c then [(lo, hi)] else []
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a | .isqrt a | .ilog2 a | .floorE a =>
      a.cBands
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b | .pow a b | .shr a b
  | .max a b | .min a b | .xor a b =>
      a.cBands ++ b.cBands
  | .sum _ b bd | .prod _ b bd => b.cBands ++ bd.cBands
  | .amp _ a | .idx _ a => a.cBands
  | .app _ as => (as.map SExpr.cBands).flatten
  | .appFun _ as x => (as.map SExpr.cBands).flatten ++ x.cBands
  | .iteCmp _ a b t e => a.cBands ++ b.cBands ++ t.cBands ++ e.cBands
  | _ => []

/-- The `(lo, hi)` of every `c`-space band read anywhere in a proposition. -/
def SProp'.cBands : SProp' → List (SExpr × SExpr)
  | .cmp _ a b => a.cBands ++ b.cBands
  | .not p => p.cBands
  | .and p q | .or p q | .imp p q | .iff p q => p.cBands ++ q.cBands
  | .allLt _ b p | .exLt _ b p => b.cBands ++ p.cBands
  | .allAmp _ p => p.cBands
  | _ => []

/-! ## §V ANTI-VACUITY — COMPILED EVIDENCE THAT THE LEAVES MEAN WHAT §1 SAYS

⚠ `SExpr.evalF` is NONCOMPUTABLE (it goes through `Real.sqrt`/`Real.exp`/`Real.pi`), so this
column cannot be a `#guard` — it has to be PROVED.  That is the honest trade: the language is
proof-only by construction, and these are the theorems that stop the tower from being a docstring.

★ The first two are the whole reason this type exists rather than an extension of `GExpr`. -/

section Evidence

private def c0 : Ctx := {}

/-- ★★★ **`-` IS TRUE SUBTRACTION, NOT ℕ-MONUS.**  `GExpr` gives `3 - 5 = 0` here; §1 forbids
    exactly that, and this is the compiled difference. -/
theorem sub_is_exact : SExpr.evalF [] 10 c0 (.sub (.lit 3) (.lit 5)) = -2 := by
  simp [SExpr.evalF]; norm_num

/-- ★★★ **`/` IS EXACT AND `//` IS FLOOR, AND THEY ARE DIFFERENT CONSTRUCTORS.**
    `GExpr` has one `div` and it floors; §1 says the two must not be the same operator. -/
theorem div_is_exact : SExpr.evalF [] 10 c0 (.div (.lit 7) (.lit 2)) = (7 : ℂ) / (2 : ℂ) := by
  simp [SExpr.evalF]


theorem fdiv_is_floor : SExpr.evalF [] 10 c0 (.fdiv (.lit 7) (.lit 2)) = 3 := by
  norm_num [SExpr.evalF, toI, show Int.fdiv 7 2 = 3 from rfl]

/-- ★ …and they DISAGREE, which is what makes keeping them apart load-bearing. -/
theorem div_ne_fdiv :
    SExpr.evalF [] 10 c0 (.div (.lit 7) (.lit 2)) ≠ SExpr.evalF [] 10 c0 (.fdiv (.lit 7) (.lit 2)) := by
  rw [div_is_exact, fdiv_is_floor]
  intro h
  rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)] at h
  norm_num at h

/-! ### The real leaves are wired to Mathlib, one theorem each -/

theorem pi_is_real_pi : SExpr.evalF [] 10 c0 .pi = (Real.pi : ℂ) := by simp [SExpr.evalF]
theorem sqrt_is_real_sqrt :
    SExpr.evalF [] 10 c0 (.sqrt (.lit 4)) = ((Real.sqrt 4 : ℝ) : ℂ) := by simp [SExpr.evalF]
theorem exp_is_real_exp :
    SExpr.evalF [] 10 c0 (.exp (.lit 1)) = ((Real.exp 1 : ℝ) : ℂ) := by simp [SExpr.evalF]
theorem sin_is_real_sin :
    SExpr.evalF [] 10 c0 (.sin (.lit 0)) = ((Real.sin 0 : ℝ) : ℂ) := by simp [SExpr.evalF]
theorem cos_is_real_cos :
    SExpr.evalF [] 10 c0 (.cos (.lit 0)) = ((Real.cos 0 : ℝ) : ℂ) := by simp [SExpr.evalF]
theorem log2_is_real_logb :
    SExpr.evalF [] 10 c0 (.log2 (.lit 8)) = ((Real.logb 2 8 : ℝ) : ℂ) := by simp [SExpr.evalF]

/-! ### …and the INTEGER leaves are DIFFERENT functions, which §1 insists on because Shor's
success bound divides by the integer floor log and writing `log2` there reads correctly and is
false. -/

theorem ilog2_is_nat_log :
    SExpr.evalF [] 10 c0 (.ilog2 (.lit 8)) = ((Nat.log 2 (toN 8) : ℕ) : ℂ) := by
  simp [SExpr.evalF]
theorem isqrt_is_nat_sqrt :
    SExpr.evalF [] 10 c0 (.isqrt (.lit 10)) = ((Nat.sqrt (toN 10) : ℕ) : ℂ) := by
  simp [SExpr.evalF]

/-- ⚠ **`ι` IS UNEXERCISED.**  §1's table defines it, so the constructor exists; the corpus writes
    it ZERO times (measured across all eight files).  Recorded rather than deleted — the grammar is
    the authority — but nothing below it is evidence that it is right, and a reader must not take
    the constructor's existence for coverage. -/
theorem iota_is_I : SExpr.evalF [] 10 c0 .iota = Complex.I := by simp [SExpr.evalF]

end Evidence

end FormalRV.QParamSpec.QParamSpec
