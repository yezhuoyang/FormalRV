import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Lean.Elab.Command

/-!
# Numeric expressions and logic of the spec language

This module is layer 1 of the spec language: the numeric tower of `GRAMMAR.md` §1 and the logic of
§2 as data. It defines contexts `Ctx`, comparisons `CmpOp`, expressions `SExpr` and propositions
`SProp'`, with `define` tables `DefEnv` and the one interpreter `SExpr.evalF` (and `SProp'.holds`),
valued in `ℂ` so that every operator is exact. It also defines the guard a `requires` puts on the
other columns (`SProp'.guard`) and the classical bands a predicate reads (`SExpr.cBands`). Its
checks wire each real leaf to Mathlib (`sqrt_is_real_sqrt`, `exp_is_real_exp`) and show that exact
division differs from floor division (`div_ne_fdiv`).

## Why a new type rather than extending `GExpr`

`GExpr.eval` returns `Nat`, so its `sub` is truncated subtraction and its `div` is floor division:
the two meanings `GRAMMAR.md` §1 forbids. There every operator is exact, and floor division is the
separate operator `//` (`SExpr.fdiv`). Adding constructors to `GExpr` cannot fix that without
changing what its existing two mean. `GExpr` remains the program sublanguage's wire arithmetic,
where ℕ is the right sort (spec functions may not appear in a program body, `GRAMMAR.md` §9.3);
`SExpr` is the spec sublanguage.

## The one semantics

Values are in `ℂ` because §1's tower tops out there (`ω(k, N)`, `ι`), and a single result sort is
what keeps one interpreter. Integer- and real-valued fragments are recovered through the real part,
and the grammar's comparisons, which are on integer-valued expressions, read `.re` in
`SProp'.holds`. `Σ` and `Π` bind a variable, so the context grows under them (`Ctx.withVar`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec

open Complex

/-! ## §0 Contexts

Three binder classes reach an expression, and they are kept apart because the grammar keeps them
apart (§4 "the five binders"):
* `vars` — `params`, loop variables, and the variables `Σ`/`Π`/`∀`/`∃` bind.  ℂ-valued.
* `arrs` — array-valued parameters (`P[k]`, `w[j]`), the GE2021 window widths.
* `amps` — the declared amplitude families (`amps α`), quantified by `∀α .`. -/

/-- A spec-language evaluation context. -/
structure Ctx where
  vars : List (String × ℂ) := []
  arrs : List (String × (ℕ → ℂ)) := []
  amps : List (String × (ℕ → ℂ)) := []
  /-- The register contents that a band read decodes. One function serves both `q[…]` and `c[…]`.
  The default is all `false`, so a band read with no register supplied is `0`. -/
  regs : ℕ → Bool := fun _ => false
  /-- **The record base — the program's declared qubit width.**  `c[j]` is wire `rbase + j`.

  It is supplied from the `q:` expression of the unit's declaration line, which `SpecBlock.qWidth`
  parses. It is not the value of the variable called `rec`: `FormalRV/Examples/DJ/DJLegacy.prog`
  declares `program[q: rec + n, c: n]`, so its records start at `rec + n`, and `[rec, rec+n)` is
  padding. -/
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

/-- ℂ → ℤ, the way every integer-valued position in the grammar reads its argument.
    `Int.floor` of the real part.  A genuinely non-integral value in an integer position is a
    spec bug, and `floor` is what the grammar's own `floor e` leaf does — so this is not a silent
    coercion invented here, it is §1's integer leaf applied at the boundary. -/
noncomputable def toI (z : ℂ) : ℤ := ⌊z.re⌋

/-- …and ℂ → ℕ, for the positions that index a band or an array. -/
noncomputable def toN (z : ℂ) : ℕ := (toI z).toNat

/-- **A literal survives the ℂ boundary.**  Without this `toI (evalF … (.lit 0))` is opaque, so
    a parsed clause `0 < n` reaches `omega` as `⟨opaque⟩ < ⟨opaque⟩` and closes nothing.  -/
@[simp] theorem toI_natCast (n : ℕ) : toI ((n : ℂ)) = (n : ℤ) := by
  simp [toI]

/-! ## §1 Comparisons — `GRAMMAR.md` §2, non-associative -/

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- **A comparison is a `Prop`, and an integer one.**

The `.cmp` arm gives an inequality over ℤ. An arm that produced `someBool = true` over ℂ would be
logically fine and practically useless: every proof's precondition is destructured and closed by
`omega`, and `omega` cannot see through a `Bool` equation or through ℂ.

And it is not a second evaluator.  `evalF` remains the one expression semantics; `toI` is the
same boundary projection already used for band indices, loop bounds and array subscripts.  §2's
comparisons are on integer-valued expressions — the grammar says so, and the corpus agrees: all
90 `requires` lines contain zero real or complex leaves. -/
-- `@[reducible]`, and that is not cosmetic: `omega` unfolds only reducible definitions, so a
-- plain `def` here leaves every parsed clause opaque to the tactic that closes it everywhere.
@[reducible] def CmpOp.rel : CmpOp → ℤ → ℤ → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => b < a
  | .ge, a, b => b ≤ a

/-- **The same operators, at the real sort.**  `GRAMMAR.md` §3 is sort-stratified: a
comparison means the same thing at ℕ, ℤ and ℝ.  `CmpOp.rel` floors to ℤ, which is right for an
index or a width and catastrophic for a probability.

**Why this exists: the floored comparison is vacuous.**  An `outcomesHolds` that compared
`toI (bandReadsProb …)` against `toI (…)` would compare `⌊p⌋` against `⌊q⌋`.  Every probability
strictly below `1` floors to `0`, so Grover's `outcomes Pr[c[0,n) = s] = groverProb(n,k)` would
read `0 = 0` — true of any program whatsoever, including one that never touches the record band.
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

/-! ## §2 The expression tower — `GRAMMAR.md` §1, one constructor per row -/

/-- `QParamSpec` expressions.  Every operator is exact; the only rounding in the language is at the
    three integer leaves and at `//`, `%`, `>>`, each of which is a separate constructor from its
    exact counterpart. -/
inductive SExpr where
  /-- a `params` entry, a loop variable, or a `Σ`/`Π`/`∀`/`∃`-bound variable -/
  | var   (s : String)
  /-- a natural literal -/
  | lit   (n : ℕ)
  /-- unary negation — §1 row 2.  Negatives are ordinary values. -/
  | neg   (a : SExpr)
  | add   (a b : SExpr)
  /-- True subtraction.  Not monus.  This is the row `GExpr` gets wrong. -/
  | sub   (a b : SExpr)
  | mul   (a b : SExpr)
  /-- Exact division, result in ℝ/ℂ.  Not floor.  The other row `GExpr` gets wrong. -/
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
  /-- the real leaves — §1: `sqrt` `log2` `exp` `sin` `cos`. -/
  | sqrt  (a : SExpr)
  | log2  (a : SExpr)
  | exp   (a : SExpr)
  | sin   (a : SExpr)
  | cos   (a : SExpr)
  /-- `pi` -/
  | pi
  /-- the integer leaves — §1: `isqrt` `ilog2` `floor`.  Distinct symbols from the real ones;
      Shor's success bound divides by the integer floor log and writing `log2` there is a false
      statement that reads correctly. -/
  | isqrt (a : SExpr)
  | ilog2 (a : SExpr)
  | floorE (a : SExpr)
  /-- `ω(k, N) = exp(2πi·k/N)`, root of unity. -/
  | omega (k n : SExpr)
  /-- `ι` — the imaginary unit.  Not `i`, which is an ordinary identifier and a loop variable in
      118 loops. -/
  | iota
  /-- an array-valued parameter, `P[k]`. -/
  | idx   (name : String) (i : SExpr)
  /-- an amplitude application, `α(e)`. -/
  | amp   (name : String) (i : SExpr)
  /-- a `define` call, `f(e₁, …, eₙ)`. -/
  | app   (f : String) (args : List SExpr)
  /-- a function-valued `define`, applied: `f(e₁, …, eₙ)(x)`.
      `Grover.prog` writes `define grvMark(s, α)(x) = α(x) - 2 * grvDelta(x, s) * α(s)`,
      and `{{ Σ x < 2^n . grvMark(s, α)(x) * (…) }}` applies it.  The second parameter list is
      not sugar for a longer first one: the corpus passes an amplitude family in the first list and
      an index in the second, so flattening them would put an amplitude where an index is read. -/
  | appFun (f : String) (args : List SExpr) (x : SExpr)
  /-- **A band, read as a value** — `c[lo, hi)` / `c[lo, hi : s)` / `c[e]` in an expression
      position, LSB-first (§6).  `Gidney2025` writes
      `c[mBase, mBase + stride*width : stride) = mr` inside a `requires`, so a band is not only a
      writer target; it is also a number.

      The three expressions are inline rather than a `Band` field, because `Band` mentions `SExpr`
      and an `SExpr` node carrying a `Band` would make the two types mutually recursive. `stride` is
      `lit 1` for a contiguous band; a single wire `c[e]` is `lo = e`, `hi = e+1`. -/
  | bandRead (sp : Space) (lo hi stride : SExpr)
  /-- `if l ⋈ r then a else b`, with one comparison as the condition. A condition of type `SProp'`
  would make `SExpr` and `SProp'` mutually recursive. -/
  | iteCmp (op : CmpOp) (l r : SExpr) (a b : SExpr)
  deriving Repr, Inhabited, Lean.ToExpr

/-- Capture-free enough for its one use: rewriting a recursive `define`'s step case from the
    binder `k` (meaning "the predecessor") to `k - 1` (meaning "the argument minus one").
    `sum`/`prod` shadow their binder, so substitution stops there — without that guard,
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
  --
  | .app f as     => .app f (as.map (go fuel v r))
  | .appFun f as x => .appFun f (as.map (go fuel v r)) (go fuel v r x)
  | .bandRead sp lo hi st => .bandRead sp (go fuel v r lo) (go fuel v r hi) (go fuel v r st)
  | .iteCmp op l rr a b =>
      .iteCmp op (go fuel v r l) (go fuel v r rr) (go fuel v r a) (go fuel v r b)

/-! ## §3 Logic — `GRAMMAR.md` §2 -/

/-- `QParamSpec` propositions, over `SExpr`. The type `SProp` of
`FormalRV/QParamSpec/Core/SpecAst.lean` is similar, over `GExpr`, and has no `∀α`. -/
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
  /-- `∀α . P`: a quantifier over a declared amplitude family (§4). -/
  | allAmp (a : String) (body : SProp')
  -- There is no constructor for a call to a proposition-valued `define`: the parser expands such a
  -- call where it occurs. An interpreter arm for it would recurse into the looked-up body, so
  -- `holds` would be well-founded instead of structural and would not reduce by definition, and
  -- `obtain ⟨h₁,…,h₅⟩ := hw` would fail on a parsed precondition.
  deriving Repr, Inhabited, Lean.ToExpr

/-- Substitute an expression for a variable inside a proposition — what parser-side expansion of
    a proposition-valued `define` needs.  `allLt`/`exLt` shadow their binder, so substitution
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

/-! ## §4 The one interpreter

`SExpr.evalF` and `SProp'.holds` are the functions that give these types their meaning. No example
defines another. -/

/-- A `define`'s two parameter lists and its body (§5).  `second` is empty for the ordinary form
    and holds the trailing binder for a function-valued define (`grvMark(s, α)(x)`).

    A `define` may be recursive, as `zeroBits(0, s)` / `zeroBits(k+1, s)` of `Grover.prog` is, so
    evaluation is bounded by fuel. A call that runs out of fuel yields `0`.

`Lean.ToExpr` is derived so that `qparmspec_defs` can reflect a `DefEnv` into a Lean constant. -/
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
  -- `.app` and `.appFun` are the arms that consume fuel. A `define` may be recursive, and at zero
  -- fuel the call yields `0`.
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
          -- an amplitude argument arrives as a name in `args`; binding it as a plain value
          -- would lose the family.  The corpus only ever passes a declared `amps` name, so the
          -- binding below carries it through `vars` and `Ctx.lookupAmp` still finds the family
          -- under its own name in `c.amps`.
          let c' : Ctx := { c with vars := (d.second.zip [xv]) ++ (d.params.zip vals) ++ c.vars }
          SExpr.evalF de f c' d.body

/-- The six comparisons, as the condition of an `if`. `=` and `≠` compare complex values, and the
other four compare real parts. -/
noncomputable def cmpHolds : CmpOp → ℂ → ℂ → Bool
  | .eq, x, y => decide (x = y)
  | .ne, x, y => decide (x ≠ y)
  | .lt, x, y => decide (x.re < y.re)
  | .le, x, y => decide (x.re ≤ y.re)
  | .gt, x, y => decide (y.re < x.re)
  | .ge, x, y => decide (y.re ≤ x.re)

end

/-- Proposition-valued `define`s: name ↦ (parameter names, body).  Separate from `DefEnv`
    because the two have different result sorts; a single environment would need a sum body and
    would let a numeric call land in a proposition position without the parser noticing. -/
abbrev PDefEnv := List (String × (List String × SProp'))

/-- The meaning of an `SProp'` as a `Prop`, by structural recursion. `fuel` is passed to
`SExpr.evalF`, which needs it for recursive `define`s. -/
noncomputable def SProp'.holds (de : DefEnv) (fuel : ℕ) : Ctx → SProp' → Prop
  | _, .tt            => True
  | _, .ff            => False
  -- a genuine ℤ `Prop`, not a `Bool` equation — see `CmpOp.rel`.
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

/-! ## §4a The guard a `requires` puts on the block's other columns

Why the antecedent and not the whole `requires`.  `Shor.prog`'s `spec shor` opens `∀ r < N .` and
its `requires` is `BasicSetting(a,r,N,m,bits) → …` — an implication, so that `pre` is satisfiable
(`ProgramRow` §11).  That makes `requires` useless as a guard: at a `j` that is not the order, the
antecedent is false, so `holds (imp ant cons)` is true, and guarding a column on `requires` itself
would admit every `j` and constrain nothing.

The antecedent is the guard.  `∀ r < N . P(r) → Q` means "for every `r` that satisfies `P`", and
`P` is exactly what the other columns may assume about `r`.  A block whose `requires` is not an
implication guards on `.tt`, so nothing already stated changes shape. -/

/-- The hypothesis a block's `requires` grants its other columns at each binder instance. -/
def SProp'.guard : SProp' → SProp'
  | .imp l _ => l
  | _        => .tt

/-- a non-implication `requires` guards on `tt` — the columns of every block that does not use
    the antecedent idiom are unaffected. -/
theorem SProp'.guard_of_not_imp (p : SProp') (h : ∀ l r, p ≠ .imp l r) : p.guard = .tt := by
  cases p <;> simp [SProp'.guard] at *

/-! ## §4b The `c`-bands a predicate reads

`Pr[ rFound(c[0,m), m, r, a, N) ]` is an event, not a band read: the band is an argument.  Its
characteristic projector depends on which record bits the event reads, so these are collected from
the syntax. `.q` reads are not collected, because an event ranges over classical outcomes. -/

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

/-! ## §V Checks that the leaves mean what §1 says

`SExpr.evalF` is noncomputable (it goes through `Real.sqrt`, `Real.exp` and `Real.pi`), so these
checks are theorems and not `#guard`s. -/

section Evidence

private def c0 : Ctx := {}

/-- **`-` is true subtraction, not ℕ-monus.**  `GExpr` gives `3 - 5 = 0` here; §1 forbids
    exactly that, and this is the compiled difference. -/
theorem sub_is_exact : SExpr.evalF [] 10 c0 (.sub (.lit 3) (.lit 5)) = -2 := by
  simp [SExpr.evalF]; norm_num

/-- **`/` is exact and `//` is floor, and they are different constructors.**
    `GExpr` has one `div` and it floors; §1 says the two must not be the same operator. -/
theorem div_is_exact : SExpr.evalF [] 10 c0 (.div (.lit 7) (.lit 2)) = (7 : ℂ) / (2 : ℂ) := by
  simp [SExpr.evalF]

theorem fdiv_is_floor : SExpr.evalF [] 10 c0 (.fdiv (.lit 7) (.lit 2)) = 3 := by
  norm_num [SExpr.evalF, toI, show Int.fdiv 7 2 = 3 from rfl]

/-- Exact and floor division differ at `7` and `2`. -/
theorem div_ne_fdiv :
    SExpr.evalF [] 10 c0 (.div (.lit 7) (.lit 2)) ≠
    SExpr.evalF [] 10 c0 (.fdiv (.lit 7) (.lit 2)) := by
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

/-! ### …and the integer leaves are different functions, which §1 insists on because Shor's
success bound divides by the integer floor log and writing `log2` there reads correctly and is
false. -/

theorem ilog2_is_nat_log :
    SExpr.evalF [] 10 c0 (.ilog2 (.lit 8)) = ((Nat.log 2 (toN 8) : ℕ) : ℂ) := by
  simp [SExpr.evalF]
theorem isqrt_is_nat_sqrt :
    SExpr.evalF [] 10 c0 (.isqrt (.lit 10)) = ((Nat.sqrt (toN 10) : ℕ) : ℂ) := by
  simp [SExpr.evalF]

/-- `ι` evaluates to the imaginary unit. -/
theorem iota_is_I : SExpr.evalF [] 10 c0 .iota = Complex.I := by simp [SExpr.evalF]

end Evidence

end FormalRV.QParamSpec.QParamSpec
