/-
  FormalRV.QParamSpec.Core.SpecAst — ★★★ **THE PROPOSITION LAYER, AS DATA, PLUS ONE INTERPRETER.**

  This is the spec-side twin of `Circ`: `Circ` is an inductive that a parser builds and that
  `toBaseCom ∘ c_eval` gives ONE fixed meaning to; `SProp` is an inductive that the SAME parser
  builds (`FormalRV/QParamSpec/Parser.lean` §8) and that `SProp.holds` gives ONE fixed meaning to.  There is
  no second interpreter, and there is no path by which a `.prog` file emits a `Prop` directly —
  that would need raw `Expr` surgery, which this tree does nowhere.

  ⚠ WHY DATA AND NOT `Prop`.  A parser that produced a `Prop` would have to be a macro building
  `Expr`s by hand; every mistake would be a mistake in an unchecked metaprogram.  Here the parser
  is ordinary total Lean returning an ordinary inductive, the reflection is one line per
  constructor (`FormalRV/QParamSpec/FromProg.lean`), and the MEANING is a `def … : Prop` the kernel unfolds.

  ★ ARITHMETIC IS `GExpr`, REUSED, NOT RE-INVENTED.  `GExpr` already has `+ - · / ^ mod`, array
  reads and a bounded conditional, and `FormalRV/QParamSpec/Parser.lean`'s `parseExpr` already reads it.  A
  second expression language would be exactly the duplication this project forbids.
  ⚠ TWO CONSEQUENCES, RECORDED RATHER THAN DISCOVERED (see `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` §1, which
  mandates EXACT `-` and `/` with `//` for floor):
    * `GExpr.sub` is ℕ-MONUS   — `a - b` is `0` when `b > a`, not a negative number;
    * `GExpr.div` is FLOOR div — `a / b` is `⌊a/b⌋`, i.e. the grammar's `//`.
  So `SProp` over `GExpr` is faithful to the grammar only on the ℕ fragment that mentions neither.
  A `requires` that subtracts or divides is therefore currently a claim about ℕ-monus/floor, and
  closing that gap is a NUMERIC-TOWER change (ℤ/ℝ), not a proposition-layer change.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  ## §0 ★★★ THE LOCATOR MAP — EVERY PIECE OF THE SPEC LANGUAGE, AND ITS ONE HOME

  The spec language has SIX parts and each lives in EXACTLY ONE place.  Before adding anything,
  find it here and EXTEND IT IN PLACE.  If a change seems to need a new file, a new inductive or a
  second traversal, that is the signal to stop and re-read this map — not to add one.

    | part                     | the one home                     | the one name              |
    |--------------------------|----------------------------------|---------------------------|
    | ARITHMETIC syntax        | `FormalRV/…/GateLang.lean`       | `GExpr`                   |
    | ARITHMETIC semantics     | `FormalRV/…/GateLang.lean`       | `GExpr.eval`              |
    | PROPOSITION syntax       | **this file, §1–§2**             | `CmpOp`, `SProp`          |
    | PROPOSITION semantics    | **this file, §3**                | `SProp.holdsIn` / `.holds`|
    | SCOPE checking           | **this file, §4**                | `.freeVars`, `.arrSyms`   |
    | SUBSTITUTION             | **this file, §4b**               | `SProp.substE`            |
    | a whole `spec` block     | **this file, §5**                | `SpecDecl`                |
    | a `define` declaration   | **this file, §5b**               | `DefBody`, `DefineDecl`   |
    | PARSING (text → data)    | `FormalRV/QParamSpec/Parser.lean` §8        | `parseSProp`,`parseSpecBlock` |
    | PRINTING (data → text)   | `FormalRV/QParamSpec/Show.lean`             | `renderSProp`,`renderSpec`|
    | REFLECTION + the command | `FormalRV/QParamSpec/FromProg.lean`         | `ToExpr SProp`, `spec_def`|

  ★ `define` IS A MACRO, NOT A CONSTRUCTOR.  `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` §5's non-recursive `define`
  is EXPANDED BY THE PARSER at each call site (`FormalRV/QParamSpec/Parser.lean` §2c), so `SProp` gains no
  constructor for it, `holdsIn` is untouched, `ToExpr` needs no new arm, and the reflected datum is
  the fully-expanded proposition — which is what keeps every consumer's `Iff.rfl` pin working.
  ⚠ RECURSIVE `define` (§5's `f(0,…)` / `f(k+1,…)` shape) CANNOT be expanded this way and is
  REFUSED, by name, with `Err.specDefineRecursive`.  It is not half-implemented and not ignored.

  The surface grammar these implement is `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` — §1 numerics, §2 logic,
  §3 precedence, §4 names/binders, §5 `define`, §6 state, §7 the five-line surface.

  ## §0.1 ⚠⚠ ACCUMULATE, DO NOT DUPLICATE — the rules that keep it one language
  ⚠ Rule 0 is an OWNER RULE and outranks the rest; rules 1-5 are how the language stays single.

  1. **ONE proposition type.**  Every new logical form is a CONSTRUCTOR of `SProp`, never a new
     inductive and never a lane-local `Prop` helper.  Adding a constructor costs one arm in each
     of `holdsIn`, `freeVars`, `arrSyms`, `parseSProp`, `renderSProp`, `ToExpr` — that six-arm
     cost is the POINT: it is what keeps parser, printer and meaning in step.
  2. **ONE expression type.**  Arithmetic is `GExpr`.  If a spec needs arithmetic `GExpr` lacks,
     extend `GExpr` — do not introduce an `SExpr`.  ⚠ Adding a `GExpr` constructor breaks every
     total match on it repo-wide, so weigh it; but a parallel type is worse, permanently.
  3. **ONE interpreter.**  `SProp.holdsIn` is the only function from `SProp` to `Prop`.  A lane
     that wants a different reading of a clause is asking for a different CLAUSE, not a second
     denotation.  There is no `holdsAt`, no `holds'`, no per-lane unfolding lemma set.
  4. **ONE parser, ONE printer.**  `scripts/check_one_grammar.py` REFUSES a second `parseFile` or
     `renderFile` under `FormalRV/QParamSpec/`, and `scripts/check_spec_one_home.py` refuses a second `SProp`
     inductive or a second interpreter.  Both self-test their detectors before scanning.
  0. ⚠⚠⚠ **NO NEW SPEC SYNTAX WITHOUT THE OWNER'S APPROVAL.  THIS RULE OUTRANKS THE OTHER FIVE.**
     Owner, 2026-08-20: *"Please never ever add new spec syntax unless I approve.  You are only
     allowed to use existing specTerm framework."*
     FORBIDDEN without an explicit approval, however convenient, however small:
       * a new `SProp` constructor — including an unbounded `∀`/`∃`, a new connective, a modality;
       * a new `GExpr` constructor — including an array-LENGTH operator, exact `-`, exact `/`;
       * a new surface keyword or a new `.prog` line form;
       * a new `Err` case that ADMITS something previously refused (loosening IS a syntax change).
     ⚠ The correct response to "the language cannot say this" is to STOP AND ASK — not to add a
     constructor, and NOT to smuggle the content in as a Lean-side conjunct beside the parsed
     clause.  Two clauses that have already hit this wall and were left as declared Lean glue, on
     purpose, are the precedent: `LookupW`'s `hlen : tbl.length = 2^d` (arrays are TOTAL by §4, so
     there is no length operator) and Grover's `env = groverEnv …` (an equation over `VarEnv`
     values, which is not a statement about the program at all).
  5. **REUSE THE LANE PATTERN, DO NOT REINVENT IT.**  Three lanes are already migrated and they
     are the template — read one before starting a fourth:
       * `FormalRV/QParamSpec/DJ.lean`        — the simplest: `def <lane>_W … := <name>.holds dim env []`
                                          plus `<lane>_W_eq … := Iff.rfl`.
       * `FormalRV/QParamSpec/Grover.lean`    — ★ THE BEST PATTERN.  Keep the old field names as THEOREMS
                                          stated at the bare-variable types, projecting through
                                          `(…_eq …).mp`.  Absorbs the whole `omega`-spelling cost
                                          in ~6 accessor sites and leaves ~25 consumers untouched.
       * `FormalRV/QParamSpec/MeasAdder.lean` — what it costs WITHOUT that indirection: 18 sites, and 4
                                          of them in the `.mpr` (construction) direction.
  ══════════════════════════════════════════════════════════════════════════════════════════════
-/
import FormalRV.QParam.GateLang

namespace FormalRV.QParamSpec.Core

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1 The six comparisons -/

/-- The comparison relations of `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` §2.  Non-associative, level 9. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

/-- What a comparison MEANS.  ⚠ A `def … : Prop` written as a total `match` on the operator, so
    that at a LITERAL operator (which is all a parsed spec ever contains) it iota-reduces to the
    ordinary Lean relation — `CmpOp.rel .lt 0 k` whnf's to `0 < k`, not to an opaque application.
    That reduction is what lets a consumer write `hw.1 : 0 < djN env` with no rewriting. -/
def CmpOp.rel : CmpOp → Nat → Nat → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b

/-- How the surface spells each comparison (the CANONICAL, Unicode spelling). -/
def CmpOp.spelling : CmpOp → String
  | .eq => "=" | .ne => "≠" | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥"

/-! ## §2 The proposition layer -/

/-- ★★★ **A SPECIFICATION PROPOSITION, AS DATA.**

    One constructor per production of `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` §2.  ⚠ `allLt`/`exLt` are the
    **bounded** quantifiers — the grammar has no unbounded one, and an unbounded `∀` over ℕ is
    exactly the shape whose bound a reader cannot check. -/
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

/-- ★ **THE RESERVED AMBIENT WIDTH.**  `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` §4: `dim` is "a RESERVED name,
    always in scope … not a `params` entry and must not be declared as one".

    ⚠ It is an `abbrev` deliberately: `SProp.holds` conses `(dimVar, dim)` onto the environment,
    and a REDUCIBLE constant is unfolded by `whnf` without thought, so the `String.beq` that
    `GExpr.eval`'s `List.find?` performs against it still reduces at a SYMBOLIC `env`.  That
    reduction is the whole reason a consumer's `0 < djN env` ascription still type-checks. -/
abbrev dimVar : String := "dim"

/-! ## §3 ★★★ THE ONE INTERPRETER

⚠ Modelled on `FormalRV/QParamSpec/Parser.lean`'s shipped `underBinders`/`WireObligation.holds`: a
structurally recursive `def … : Prop` with the recursive argument LAST, so the environment may
grow under a binder.  It is deliberately NOT `partial` — a `partial def` is kernel-opaque and
nothing would reduce.

★ **`and` DENOTES `∧`, AND LEAN'S `∧` IS RIGHT-ASSOCIATIVE.**  Together with right-associative
parsing (`FormalRV/QParamSpec/Parser.lean` §8) this makes `a ∧ b ∧ c ∧ d ∧ e` denote a RIGHT-NESTED `And`,
which is what an `obtain ⟨h₁, h₂, h₃, h₄, h₅⟩` destructuring needs.  A left-associative parse
would denote `(((a ∧ b) ∧ c) ∧ d) ∧ e`, and every five-way destructuring in the tree would break.
⚠ This is a deliberate DIVERGENCE from `00_GRAMMAR.md` §3, which lists `∧`/`∨` as left-associative.
The reasoning is written out at `FormalRV/QParamSpec/Parser.lean` §2b, at the parser that makes the choice. -/

/-- The meaning of an `SProp` in an environment that ALREADY BINDS `dim`.  Use `SProp.holds`. -/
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

/-- ★★★ **WHAT A PARSED `requires` ASSERTS.**

    `dim` — the ambient device width — is a RESERVED name and is bound HERE, by CONSING
    `("dim", dim)` onto the front of the environment.  Two things follow, and both are the point:

    * a spec may write `dim` anywhere §1 admits a number, with no `params` entry (grammar §4);
    * consing at the FRONT means `dim` SHADOWS any homonym, and — because `"dim"` is a literal —
      `GExpr.eval`'s lookup of any OTHER name steps past it definitionally.  So
      `(GExpr.var "n").eval (("dim", d) :: env) []` is DEFEQ to `(GExpr.var "n").eval env []`
      at a symbolic `env`, which is what keeps `FormalRV/QParamSpec/DJ.lean`'s `djN env` visible.

    ⚠ WITHOUT this binding, `dim` would parse as `GExpr.var "dim"` and `GExpr.eval` returns `0`
    for an unbound name — so `n + 1 ≤ dim` would silently become `n + 1 ≤ 0`, i.e. a precondition
    that is FALSE everywhere.  An unsatisfiable spec, not a wrong-looking one.  The parser
    additionally REFUSES `dim` as a `params` entry (`FormalRV/QParamSpec/Parser.lean` §8). -/
def SProp.holds (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (p : SProp) : Prop :=
  p.holdsIn ((dimVar, dim) :: env) aenv

/-! ## §4 Scope — a typo must not silently read as `0`

⚠ `GExpr.eval` returns `0` for an unbound name, so an unchecked free variable in a `requires` is
not a parse error but a SILENT `0`, and `n + 1 ≤ dim` with `dim` unbound is false-everywhere.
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

/-! ## §4b SUBSTITUTION — what a `define` CALL EXPANDS TO

★★★ **THIS IS THE WHOLE OF `define`.**  A call `f(e₁, …, eₖ)` becomes `body[xᵢ ↦ eᵢ]`, computed
HERE and at parse time.  `GExpr.subst` already does the arithmetic half (`GateLang.lean`) and it is
unconditionally capture-free, because `GExpr` HAS NO BINDERS.  `SProp` does — `allLt`/`exLt` — so
this function has to be capture-AVOIDING, and that is the only reason it is not one line per
constructor.

⚠ THE CAPTURE IS REAL AND IT IS SILENT.  `define Order(a, r, N) = … ∀ s < r . …` called as
`Order(2, s, 15)` from inside a `∀ s < n .` at the call site would, under a naive substitution,
put the CALLER's `s` under the BODY's `∀ s` and make the clause say something else — a spec that
is readable, self-consistent and wrong, which is precisely the failure mode `00_GRAMMAR.md` §5
warns about.  The binder is α-RENAMED instead (`freshName`), so no input is refused for it. -/

/-- A name not in `avoid`, obtained by priming.  ⚠ FUELLED, not `partial`: a `partial def` is
    kernel-opaque, and this runs inside the parser whose output the kernel later sees. -/
def freshName : Nat → List String → String → String
  | 0,        _,     v => v
  | fuel + 1, avoid, v => if avoid.contains v then freshName fuel avoid (v ++ "'") else v

/-- ★ **CAPTURE-AVOIDING SUBSTITUTION OF `GExpr`s FOR VARIABLES.**  `σ` is looked up by name;
    a binder SHADOWS an entry of `σ`, and is α-renamed when an entry's VALUE would be captured. -/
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

/-- ★ **A `spec <unit>:` BLOCK.**  `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` §7 mandates five lines; PHASE 1 reads
    exactly one of them, `requires`, and `FormalRV/QParamSpec/Parser.lean` REFUSES the other four rather than
    ignoring them — a line silently dropped is a spec that says less than it appears to.

    ⚠ `requires` has no default that could be mistaken for a parse: the parser refuses a `spec`
    block with no `requires` line, so `.tt` here is only ever the `Inhabited` witness. -/
structure SpecDecl where
  /-- The unit this spec is about: `"program"`, or a gadget's name. Checked to exist. -/
  unit     : String
  /-- The arithmetic precondition. -/
  requires : SProp := .tt
  /-- ★★ **THE NAMES THE BLOCK'S `∀`/`∃` PREFIX BINDS.**  A spec block may open with a binder
      prefix on its own line — `∀ i < P + 1 . ∀ y < 2^m . ∀ x0 < 2^D .` — which scopes over the
      whole Hoare triple, `requires` included.

      ⚠ THE READER DROPPED IT, AND THE PRECONDITION READ AS VACUOUS.  The prefix line is its own
      logical line (the folder splits on `∀`), so `requires … ∧ tOff = i*primeStride + offL1`
      met `i` as a FREE name — and `GExpr.eval` reads an unbound name as `0`, i.e. the clause
      silently became `tOff = offL1`.  `checkFile` caught it as `specFreeName` only in
      `70_Gidney2025`; `30_MeasAdder`, `40_Lookup` and `50_Shor` have the same prefix and escaped
      solely because their `requires` happens not to mention the bound names.

      ★ RECORDED, NOT FOLDED INTO `requires`.  Universally closing the precondition would change
      what every one of those files' reflected `requires` MEANS — and it is not even expressible
      here: `40_Lookup`'s prefix is `∀ y < 2^W . ∀α .`, and `∀α` is an AMPLITUDE binder that this
      `SProp` has no form for.  The names are what the scope check needs, so the names are what is
      kept. -/
  binders  : List String := []
  deriving Repr, DecidableEq, Inhabited

/-! ## §5b A `define` DECLARATION — `FormalRV/QParamSpec/QParam/00_GRAMMAR.md` §5

★★★ **A `define` IS A MACRO AND ITS BODY IS ALREADY-PARSED DATA.**  `define f(x, …) = e` is stored
here as its formals and its body; a CALL is expanded by `SProp.substE` / `GExpr.subst` (§4b) at
parse time, so nothing downstream of the parser ever sees a `define` — not `holdsIn`, not `ToExpr`,
not a lane.  That is the design ruling, and its two consequences are the reason for it: `SProp`
gains no constructor (§0.1 rule 1) and the reflected proposition is the expanded one, so a
consumer's `Iff.rfl` against hand-written conjuncts keeps working.

⚠ **A BODY IS ARITHMETIC *OR* A PROPOSITION, AND WHICH ONE IS PART OF THE DECLARATION.**
`00_GRAMMAR.md` §5 gives both in one list — `carryIdx(i) = 3·i + 2` next to
`Order(a, r, N) = 0 < r ∧ …` — and they are not interchangeable: an arithmetic body may only be
called where a number is admissible and a propositional one only where a proposition is.  The
parser refuses the cross (`Err.specDefineKind`) instead of coercing, because there is no coercion
that would not be an invention.

⚠ `DefBody` IS NOT A SECOND PROPOSITION TYPE.  It is a two-way TAG over the two types that already
exist; `scripts/check_spec_one_home.py` bans a second `SProp`/`SExpr` and this is neither. -/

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

/-- ★ **ONE `define` DECLARATION.**  `formals` are stored VERBATIM, including a formal that is not
    an identifier: `define f(0, a) = …` and `define f(k+1, a) = …` are §5's RECURSIVE shape, which
    parse-time expansion cannot implement, and storing the formal as written is what lets
    `checkFile` refuse it by name rather than mis-parse it into something plausible. -/
structure DefineDecl where
  name    : String
  formals : List String
  body    : DefBody
  deriving Repr, DecidableEq, Inhabited

end FormalRV.QParamSpec.Core
