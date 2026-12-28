import FormalRV.QParam.GateLang

/-!
# The spec proposition language and its interpreter

This module defines the proposition layer of the spec language as data, the spec-side twin of
`Circ`: comparisons `CmpOp`, propositions `SProp` built by the parser, and the one interpreter
`SProp.holds`. It adds scope functions (`SProp.freeVars`, `SProp.arrSyms`) so that a misspelled
variable is not read as `0`, capture-avoiding substitution `SProp.substE` for expanding `define`
calls, the declaration of a spec block `SpecDecl`, and `define` declarations (`DefBody`,
`DefineDecl`).

## Design

`Circ` is an inductive that a parser builds and `Circ.toBaseCom` with `c_eval` gives one fixed
meaning; `SProp` is an inductive that the same parser builds (`QParamSpec/Parser.lean` §2b) and
`SProp.holds` gives one fixed meaning. No `.prog` file emits a `Prop` directly. A parser producing a
`Prop` would be a macro building `Expr`s by hand, an unchecked metaprogram; here the parser is total
Lean returning an inductive, the reflection is one line per constructor (`ToExpr SProp` and
`spec_def` in `QParamSpec/FromProg.lean`), and the meaning is a `def … : Prop` the kernel unfolds.

## Arithmetic is `GExpr`

`GExpr` is reused, not re-invented, and the parser's `parseExpr` reads it. Two consequences:
`GExpr.sub` is ℕ-monus (`a - b = 0` when `b > a`) and `GExpr.div` is floor division, whereas
`QParamSpec/QParam/GRAMMAR.md` §1 mandates exact `-` and `/`, with `//` for floor. An `SProp` is
faithful to the grammar only on the fragment that uses neither: a `requires` that subtracts or
divides is a claim about ℕ-monus or floor, and closing that gap is a numeric-tower change, not a
proposition-layer change.

## `define` is a macro

The parser expands a non-recursive `define` at each call site (`QParamSpec/Parser.lean` §1c), so
`SProp` gains no constructor, `holdsIn` and `ToExpr` are untouched, and the reflected datum is the
fully expanded proposition, which keeps consumers' `Iff.rfl` pins working. A recursive `define`
(`f(0,…)` / `f(k+1,…)`) cannot be expanded this way and is refused by name (`specDefineRecursive`).

## §0.1 Rules for extending the language

0. New spec syntax needs the owner's approval: a new `SProp` or `GExpr` constructor, a new surface
   keyword or line form, or an `Err` case that admits something previously refused. When the
   language cannot say something, ask rather than add one; `LookupW.hlen` (arrays are total, so
   there is no length operator) stays declared Lean glue for that reason.
1. One proposition type: every new logical form is a constructor of `SProp`, never a new inductive
   or a local `Prop` helper. A constructor costs one arm in each of `holdsIn`, `freeVars`,
   `arrSyms`, `parseSProp`, `renderSProp` and `ToExpr`, which keeps parser, printer and meaning in
   step.
2. One expression type: the arithmetic inside an `SProp` is `GExpr`, the type a wire index is
   written in.
3. One interpreter: `SProp.holdsIn` is the only function from `SProp` to `Prop`; a different reading
   of a clause is a different clause, not a second denotation.
-/

namespace FormalRV.QParamSpec.Core

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1 The six comparisons -/

/-- The comparison relations of `FormalRV/QParamSpec/QParam/GRAMMAR.md` §2.  Non-associative,
level 9. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

/-- What a comparison means.  A `def … : Prop` written as a total `match` on the operator, so
    that at a literal operator (which is all a parsed spec ever contains) it iota-reduces to the
    ordinary Lean relation — `CmpOp.rel .lt 0 k` whnf's to `0 < k`, not to an opaque application.
    That reduction is what lets a consumer write `hw.1 : 0 < djN env` with no rewriting. -/
def CmpOp.rel : CmpOp → Nat → Nat → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b

/-- How the surface spells each comparison (the canonical, Unicode spelling). -/
def CmpOp.spelling : CmpOp → String
  | .eq => "=" | .ne => "≠" | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥"

/-! ## §2 The proposition layer -/

/-- **A specification proposition, as data.**

    One constructor per production of `FormalRV/QParamSpec/QParam/GRAMMAR.md` §2.  `allLt`/`exLt`
    are the **bounded** quantifiers — the grammar has no unbounded one, and an unbounded `∀` over ℕ
    is exactly the shape whose bound a reader cannot check. -/
inductive SProp where
  | tt
  | ff
  | cmp   (op : CmpOp) (l r : GExpr)
  | and   (l r : SProp)
  | or    (l r : SProp)
  | not   (p : SProp)
  | imp   (l r : SProp)
  | iff   (l r : SProp)
  /-- `∀ v < bound . body` -/
  | allLt (v : String) (bound : GExpr) (body : SProp)
  /-- `∃ v < bound . body` -/
  | exLt  (v : String) (bound : GExpr) (body : SProp)
  deriving Repr, DecidableEq, Inhabited

/-- **The reserved ambient width.**  `FormalRV/QParamSpec/QParam/GRAMMAR.md` §4: `dim` is "a
    reserved name, always in scope … not a `params` entry and must not be declared as one".

    It is an `abbrev` deliberately: `SProp.holds` conses `(dimVar, dim)` onto the environment,
    and a reducible constant is unfolded by `whnf` without thought, so the `String.beq` that
    `GExpr.eval`'s `List.find?` performs against it still reduces at a symbolic `env`.  That
    reduction is the whole reason a consumer's `0 < djN env` ascription still type-checks. -/
abbrev dimVar : String := "dim"

/-! ## §3 The one interpreter

Modelled on `FormalRV/QParamSpec/Parser.lean`'s shipped `underBinders`/`WireObligation.holds`: a
structurally recursive `def … : Prop` with the recursive argument last, so the environment may
grow under a binder.  It is deliberately not `partial` — a `partial def` is kernel-opaque and
nothing would reduce.

**`and` denotes `∧`, and Lean's `∧` is right-associative.**  Together with right-associative
parsing (`FormalRV/QParamSpec/Parser.lean` §8) this makes `a ∧ b ∧ c ∧ d ∧ e` denote a right-nested
`And`, which is what an `obtain ⟨h₁, h₂, h₃, h₄, h₅⟩` destructuring needs.  A left-associative parse
would denote `(((a ∧ b) ∧ c) ∧ d) ∧ e`, and every five-way destructuring in the tree would break.
This is a deliberate divergence from `GRAMMAR.md` §3, which lists `∧`/`∨` as left-associative.
The reasoning is written out at `FormalRV/QParamSpec/Parser.lean` §2b, at the parser that makes the
choice. -/

/-- The meaning of an `SProp` in an environment that already binds `dim`.  Use `SProp.holds`. -/
def SProp.holdsIn : VarEnv → ArrEnv → SProp → Prop
  | _,   _,    .tt          => True
  | _,   _,    .ff          => False
  | env, aenv, .cmp op l r  => CmpOp.rel op (l.eval env aenv) (r.eval env aenv)
  | env, aenv, .and l r     => holdsIn env aenv l ∧ holdsIn env aenv r
  | env, aenv, .or  l r     => holdsIn env aenv l ∨ holdsIn env aenv r
  | env, aenv, .not p       => ¬ holdsIn env aenv p
  | env, aenv, .imp l r     => holdsIn env aenv l → holdsIn env aenv r
  | env, aenv, .iff l r     => holdsIn env aenv l ↔ holdsIn env aenv r
  | env, aenv, .allLt v b p => ∀ x, x < b.eval env aenv → holdsIn ((v, x) :: env) aenv p
  | env, aenv, .exLt  v b p => ∃ x, x < b.eval env aenv ∧ holdsIn ((v, x) :: env) aenv p

/-- **What a parsed `requires` asserts.**

    `dim` — the ambient device width — is a reserved name and is bound here, by consing
    `("dim", dim)` onto the front of the environment.  Two things follow, and both are the point:

    * a spec may write `dim` anywhere §1 admits a number, with no `params` entry (grammar §4);
    * consing at the front means `dim` shadows any homonym, and — because `"dim"` is a literal —
      `GExpr.eval`'s lookup of any other name steps past it definitionally.  So
      `(GExpr.var "n").eval (("dim", d) :: env) []` is defeq to `(GExpr.var "n").eval env []`
      at a symbolic `env`, which is what keeps `FormalRV/Examples/DJ/GadgetSpec.lean`'s `djN env`
      visible.

    Without this binding, `dim` would parse as `GExpr.var "dim"` and `GExpr.eval` returns `0`
    for an unbound name — so `n + 1 ≤ dim` would silently become `n + 1 ≤ 0`, i.e. a precondition
    that is false everywhere.  An unsatisfiable spec, not a wrong-looking one.  The parser
    additionally refuses `dim` as a `params` entry (`FormalRV/QParamSpec/Parser.lean` §8). -/
def SProp.holds (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (p : SProp) : Prop :=
  p.holdsIn ((dimVar, dim) :: env) aenv

/-! ## §4 Scope — a typo must not silently read as `0`

`GExpr.eval` returns `0` for an unbound name, so an unchecked free variable in a `requires` is
not a parse error but a silent `0`, and `n + 1 ≤ dim` with `dim` unbound is false-everywhere.
`FormalRV/QParamSpec/Parser.lean` §8 spends these two functions to refuse that. -/

/-- Free variables of a proposition, given the names already bound. -/
def SProp.freeVars (bound : List String) : SProp → List String
  | .tt | .ff       => []
  | .cmp _ l r      => l.freeVars bound ++ r.freeVars bound
  | .and l r | .or l r | .imp l r | .iff l r =>
      freeVars bound l ++ freeVars bound r
  | .not p          => freeVars bound p
  | .allLt v b p | .exLt v b p => b.freeVars bound ++ freeVars (v :: bound) p

/-- Array parameters a proposition reads. -/
def SProp.arrSyms : SProp → List String
  | .tt | .ff       => []
  | .cmp _ l r      => l.arrSyms ++ r.arrSyms
  | .and l r | .or l r | .imp l r | .iff l r => arrSyms l ++ arrSyms r
  | .not p          => arrSyms p
  | .allLt _ b p | .exLt _ b p => b.arrSyms ++ arrSyms p

/-! ## §4b Substitution — what a `define` call expands to

**This is the whole of `define`.**  A call `f(e₁, …, eₖ)` becomes `body[xᵢ ↦ eᵢ]`, computed
here and at parse time.  `GExpr.subst` already does the arithmetic half (`GateLang.lean`) and it is
unconditionally capture-free, because `GExpr` has no binders.  `SProp` does — `allLt`/`exLt` — so
this function has to be capture-avoiding, and that is the only reason it is not one line per
constructor.

The capture is real and it is silent.  `define Order(a, r, N) = … ∀ s < r . …` called as
`Order(2, s, 15)` from inside a `∀ s < n .` at the call site would, under a naive substitution,
put the CALLER's `s` under the BODY's `∀ s` and make the clause say something else — a spec that
is readable, self-consistent and wrong, which is precisely the failure mode `GRAMMAR.md` §5
warns about.  The binder is α-renamed instead (`freshName`), so no input is refused for it. -/

/-- A name not in `avoid`, obtained by priming.  Fuelled, not `partial`: a `partial def` is
    kernel-opaque, and this runs inside the parser whose output the kernel later sees. -/
def freshName : Nat → List String → String → String
  | 0,        _,     v => v
  | fuel + 1, avoid, v => if avoid.contains v then freshName fuel avoid (v ++ "'") else v

/-- **Capture-avoiding substitution of `GExpr`s for variables.**  `σ` is looked up by name;
    a binder shadows an entry of `σ`, and is α-renamed when an entry's value would be captured. -/
def SProp.substE (σ : List (String × GExpr)) : SProp → SProp
  | .tt         => .tt
  | .ff         => .ff
  | .cmp op l r => .cmp op (l.subst σ) (r.subst σ)
  | .and l r    => .and (substE σ l) (substE σ r)
  | .or  l r    => .or  (substE σ l) (substE σ r)
  | .not p      => .not (substE σ p)
  | .imp l r    => .imp (substE σ l) (substE σ r)
  | .iff l r    => .iff (substE σ l) (substE σ r)
  | .allLt v b p =>
      let σ'   := σ.filter (fun q => q.1 != v)
      let rng  := σ'.flatMap (fun q => q.2.freeVars [])
      if rng.contains v then
        let v' := freshName (rng.length + (p.freeVars []).length + 1) (rng ++ p.freeVars []) v
        .allLt v' (b.subst σ) (substE ((v, GExpr.var v') :: σ') p)
      else .allLt v (b.subst σ) (substE σ' p)
  | .exLt v b p =>
      let σ'   := σ.filter (fun q => q.1 != v)
      let rng  := σ'.flatMap (fun q => q.2.freeVars [])
      if rng.contains v then
        let v' := freshName (rng.length + (p.freeVars []).length + 1) (rng ++ p.freeVars []) v
        .exLt v' (b.subst σ) (substE ((v, GExpr.var v') :: σ') p)
      else .exLt v (b.subst σ) (substE σ' p)

/-! ## §5 A whole `spec` block -/

/-- **A `spec <unit>:` block.**  `FormalRV/QParamSpec/QParam/GRAMMAR.md` §7 mandates five lines;
    phase 1 reads exactly one of them, `requires`, and `FormalRV/QParamSpec/Parser.lean` refuses the
    other four rather than ignoring them — a line silently dropped is a spec that says less than it
    appears to.

    `requires` has no default that could be mistaken for a parse: the parser refuses a `spec`
    block with no `requires` line, so `.tt` here is only ever the `Inhabited` witness. -/
structure SpecDecl where
  /-- The unit this spec is about: `"program"`, or a gadget's name. Checked to exist. -/
  unit     : String
  /-- The arithmetic precondition. -/
  requires : SProp := .tt
  /-- **The names the block's `∀`/`∃` prefix binds.**  A spec block may open with a binder
      prefix on its own line — `∀ i < P + 1 . ∀ y < 2^m . ∀ x0 < 2^D .` — which scopes over the
      whole Hoare triple, `requires` included.

      The reader dropped it, and the precondition read as vacuous.  The prefix line is its own
      logical line (the folder splits on `∀`), so `requires … ∧ tOff = i*primeStride + offL1`
      met `i` as a free name — and `GExpr.eval` reads an unbound name as `0`, i.e. the clause
      silently became `tOff = offL1`.  `checkFile` caught it as `specFreeName` only in
      `Gidney2025`; `MeasAdder`, `Lookup` and `Shor` have the same prefix and escaped
      solely because their `requires` happens not to mention the bound names.

      Recorded, not folded into `requires`.  Universally closing the precondition would change
      what every one of those files' reflected `requires` means — and it is not even expressible
      here: `Lookup`'s prefix is `∀ y < 2^W . ∀α .`, and `∀α` is an amplitude binder that this
      `SProp` has no form for.  The names are what the scope check needs, so the names are what is
      kept. -/
  binders  : List String := []
  deriving Repr, DecidableEq, Inhabited

/-! ## §5b A `define` declaration — `FormalRV/QParamSpec/QParam/GRAMMAR.md` §5

**A `define` is a macro and its body is already-parsed data.**  `define f(x, …) = e` is stored
here as its formals and its body; a call is expanded by `SProp.substE` / `GExpr.subst` (§4b) at
parse time, so nothing downstream of the parser ever sees a `define` — not `holdsIn`, not `ToExpr`,
not a lane.  That is the design ruling, and its two consequences are the reason for it: `SProp`
gains no constructor (§0.1 rule 1) and the reflected proposition is the expanded one, so a
consumer's `Iff.rfl` against hand-written conjuncts keeps working.

**A body is arithmetic *or* A proposition, and which one is part of the declaration.**
`GRAMMAR.md` §5 gives both in one list — `carryIdx(i) = 3·i + 2` next to
`Order(a, r, N) = 0 < r ∧ …` — and they are not interchangeable: an arithmetic body may only be
called where a number is admissible and a propositional one only where a proposition is.  The
parser refuses the cross (`Err.specDefineKind`) instead of coercing, because there is no coercion
that would not be an invention.

`DefBody` is not a second proposition type.  It is a two-way tag over the two types that already
exist; `scripts/checks/check_spec_one_home.py` bans a second `SProp`/`SExpr` and this is neither. -/

/-- The right-hand side of a `define`: arithmetic (`GExpr`) or a proposition (`SProp`). -/
inductive DefBody where
  | expr (e : GExpr)
  | prop (p : SProp)
  deriving Repr, DecidableEq, Inhabited

/-- Free names of a body, given the names already bound (its formals). -/
def DefBody.freeVars (bound : List String) : DefBody → List String
  | .expr e => e.freeVars bound
  | .prop p => p.freeVars bound

/-- Array parameters a body reads. -/
def DefBody.arrSyms : DefBody → List String
  | .expr e => e.arrSyms
  | .prop p => p.arrSyms

/-- **One `define` declaration.**  `formals` are stored verbatim, including a formal that is not
    an identifier: `define f(0, a) = …` and `define f(k+1, a) = …` are §5's recursive shape, which
    parse-time expansion cannot implement, and storing the formal as written is what lets
    `checkFile` refuse it by name rather than mis-parse it into something plausible. -/
structure DefineDecl where
  name    : String
  formals : List String
  body    : DefBody
  deriving Repr, DecidableEq, Inhabited

end FormalRV.QParamSpec.Core
