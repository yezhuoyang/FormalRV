import FormalRV.Core.Gate

import FormalRV.Core.Symbolic.NExpr
import FormalRV.Core.Symbolic.EvalSimpCore

/-!
# Parameter expressions, predicates and wire maps

The environments `VarEnv` and `ArrEnv`, the parameter expressions `GExpr` (the carrier
`FormalRV.Symbolic.NExpr` with its constructor names re-exported in `GExpr`), the evaluator's
equation lemmas (`GExpr.eval_add`, ...), rendering (`GExpr.pretty`), scope checking and
substitution, and the parameter predicates `GPred`. Then the wire maps `MapExpr` that place a
callee's local wires in the caller's space: `MapExpr.idM`, `shift`, `pair`, `stride`, and the
composition `MapExpr.comp`, which is total through a `gen` outer map (`MapExpr.gen_comp_isSome`).
-/

namespace FormalRV.Shor.Program.GateLang

/-! ## §0. Environments -/

/-- Variable environment: loop binders and scalar program parameters — the association list
    `FormalRV.Symbolic.VarEnv`, the default `ScalarEnv` instance. -/
abbrev VarEnv : Type := FormalRV.Symbolic.VarEnv

/-- Array-parameter environment. An array parameter is just a parameter that happens to be a
    table (RNS primes, per-window widths, lookup rows). Multi-dimensional tables are flattened
    with the arithmetic already in `GExpr`. -/
abbrev ArrEnv : Type := FormalRV.Symbolic.ArrEnv

/-! ## §1. Parameter expressions -/

/-- Symbolic index/parameter expressions.  **`GExpr` IS THE ONE CARRIER**
`FormalRV.Symbolic.NExpr` (`docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §9): the constructors
`var lit add sub mul div pow mod idx ifLt recBand` are its, re-exported below so that `GExpr.var`,
`.idx n i` in a pattern and `e.pretty` keep resolving; `tableMax` (the `.qec` layer's exact table
maximum) is the one constructor this layer never wrote and now must handle in an exhaustive match.
The docstrings of the constructors — why `ifLt` is the one conditional, why `recBand` reads the
reserved `ArrEnv` key — are on the inductive itself.

**THE LAYER'S METHOD NAMES ARE TOKENS, NOT DECLARATIONS.**  `GExpr.eval`, `GExpr.subst`,
`GExpr.freeVars`, `GExpr.arrSyms`, `GExpr.prettyP` are term macros for the one function under
`FormalRV.Symbolic.NExpr`, so every spelling — `GExpr.eval env aenv e`, `e.eval env aenv` on a
term typed `GExpr`, `a.eval env aenv` on a pattern-bound subterm typed `NExpr` — elaborates to
the SAME constant, and a hypothesis spelled one way still rewrites a goal spelled another.
(A declaration alias cannot do this: field notation demands, of the first declaration it finds,
a parameter typed literally like the receiver, so `export`/`abbrev` aliases break one of the
two spellings — measured.)  The only consequence: a simp/rw/unfold list must name the constant
(`FormalRV.Symbolic.NExpr.subst`) or, for the evaluator, the layer's equation lemmas
(`GExpr.eval_add`, …), which is what the tree does. -/
abbrev GExpr : Type := FormalRV.Symbolic.NExpr

namespace GExpr
/-! The constructor names of the carrier, as REAL declarations in this namespace (a `@[match_pattern]`
abbreviation resolves in patterns and in terms, and — unlike an `export` alias — through a
restricted `open … (GExpr)`).  The binders are typed `GExpr`, not `NExpr`: field notation on a
receiver typed `GExpr` (`recE.add x`) accepts a function only if one of its parameters is typed literally
like the receiver. -/
@[match_pattern] abbrev var (s : String) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.var s
@[match_pattern] abbrev lit (n : Nat) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.lit n
@[match_pattern] abbrev add (a b : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.add a b
@[match_pattern] abbrev sub (a b : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.sub a b
@[match_pattern] abbrev mul (a b : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.mul a b
@[match_pattern] abbrev div (a b : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.div a b
@[match_pattern] abbrev pow (a b : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.pow a b
@[match_pattern] abbrev mod (a b : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.mod a b
@[match_pattern] abbrev idx (name : String) (i : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.idx name i
@[match_pattern] abbrev ifLt (x y a b : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.ifLt x y a b
@[match_pattern] abbrev tableMax (name : String) (bound : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.tableMax name bound
@[match_pattern] abbrev recBand (lo hi stride : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.recBand lo hi stride
/-- the `.qec` layer's spelling of the table read -/
@[match_pattern] abbrev arr (name : String) (i : GExpr) : FormalRV.Symbolic.NExpr := FormalRV.Symbolic.NExpr.idx name i
end GExpr

/-! ### The reserved supplier of RECORD CONTENTS — `FormalRV.Symbolic`'s, re-exported -/
export FormalRV.Symbolic (recRegsArr recRegsEnv recRegsOf decodeRecBand)

/-- Evaluate an index expression under a variable environment (and, if the expression mentions
    array parameters, an array environment — which defaults to empty).  THE ONE EVALUATOR,
    `FormalRV.Symbolic.NExpr.eval`; this is its name in the program layer. -/
/- The evaluator has an optional parameter, so its token is the APPLIED form only: a bare
   constant would be eta-expanded with the default and then refuse its explicit arguments. -/
syntax "GExpr.eval" (ppSpace colGt term:max)+ : term
macro_rules | `(GExpr.eval $args*) => `(FormalRV.Symbolic.NExpr.eval $args*)

/-! ### The evaluator's equations, in this layer's spelling and in the shapes its proofs use

These are the arm equations the former definition generated, one per constructor, in the
association-list environment and in the `find?` shapes the proofs were written against.  Every
`simp … [GExpr.eval, …]` of the tree names these (plan §9). -/
theorem GExpr.eval_var (env : VarEnv) (aenv : ArrEnv) (s : String) :
    GExpr.eval env aenv (.var s) = ((env.find? (fun p => p.1 == s)).map (·.2)).getD 0 := rfl
theorem GExpr.eval_lit (env : VarEnv) (aenv : ArrEnv) (n : Nat) :
    GExpr.eval env aenv (.lit n) = n := rfl
theorem GExpr.eval_add (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    GExpr.eval env aenv (.add a b) = GExpr.eval env aenv a + GExpr.eval env aenv b := rfl
theorem GExpr.eval_sub (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    GExpr.eval env aenv (.sub a b) = GExpr.eval env aenv a - GExpr.eval env aenv b := rfl
theorem GExpr.eval_mul (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    GExpr.eval env aenv (.mul a b) = GExpr.eval env aenv a * GExpr.eval env aenv b := rfl
theorem GExpr.eval_div (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    GExpr.eval env aenv (.div a b) = GExpr.eval env aenv a / GExpr.eval env aenv b := rfl
theorem GExpr.eval_pow (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    GExpr.eval env aenv (.pow a b) = GExpr.eval env aenv a ^ GExpr.eval env aenv b := rfl
theorem GExpr.eval_mod (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    GExpr.eval env aenv (.mod a b) = GExpr.eval env aenv a % GExpr.eval env aenv b := rfl
theorem GExpr.eval_idx (env : VarEnv) (aenv : ArrEnv) (n : String) (i : GExpr) :
    GExpr.eval env aenv (.idx n i)
      = match aenv.find? (fun p => p.1 == n) with
        | some p => p.2 (GExpr.eval env aenv i)
        | none   => 0 := rfl
theorem GExpr.eval_ifLt (env : VarEnv) (aenv : ArrEnv) (x y a b : GExpr) :
    GExpr.eval env aenv (.ifLt x y a b)
      = if GExpr.eval env aenv x < GExpr.eval env aenv y then GExpr.eval env aenv a
        else GExpr.eval env aenv b := rfl
theorem GExpr.eval_tableMax (env : VarEnv) (aenv : ArrEnv) (n : String) (b : GExpr) :
    GExpr.eval env aenv (.tableMax n b)
      = FormalRV.Symbolic.tableMaximum (FormalRV.Symbolic.tableOf aenv n) (GExpr.eval env aenv b) := rfl
theorem GExpr.eval_recBand (env : VarEnv) (aenv : ArrEnv) (lo hi st : GExpr) :
    GExpr.eval env aenv (.recBand lo hi st)
      = decodeRecBand (recRegsOf aenv) (GExpr.eval env aenv lo) (GExpr.eval env aenv hi)
          (GExpr.eval env aenv st) := rfl

-- the program layer's members of the `nexpr_eval` simp set (`Core/Symbolic/EvalSimp.lean`):
-- exactly the evaluator's equations in this layer's spelling (see EvalSimpCore.lean)
attribute [nexpr_eval] FormalRV.Shor.Program.GateLang.GExpr.eval_var
  FormalRV.Shor.Program.GateLang.GExpr.eval_lit FormalRV.Shor.Program.GateLang.GExpr.eval_add
  FormalRV.Shor.Program.GateLang.GExpr.eval_sub FormalRV.Shor.Program.GateLang.GExpr.eval_mul
  FormalRV.Shor.Program.GateLang.GExpr.eval_div FormalRV.Shor.Program.GateLang.GExpr.eval_pow
  FormalRV.Shor.Program.GateLang.GExpr.eval_mod FormalRV.Shor.Program.GateLang.GExpr.eval_idx
  FormalRV.Shor.Program.GateLang.GExpr.eval_ifLt FormalRV.Shor.Program.GateLang.GExpr.eval_tableMax
  FormalRV.Shor.Program.GateLang.GExpr.eval_recBand

/-- Is this node an `add`/`sub`?  Used to parenthesize a RIGHT operand of `+`/`-`. -/
def _root_.FormalRV.Symbolic.NExpr.isAddSub : FormalRV.Symbolic.NExpr → Bool
  | .add _ _ | .sub _ _ => true
  | _                   => false

/-- Render, parenthesizing `+`/`-` under a tighter operator — the PROGRAM dialect (`·`, `^(…)`).

The right operand of `+`/`-` is parenthesized when it is itself `+`/`-`. `+`/`-` read
left-associatively, so without this `add a (sub b c)` and `sub (add a b) c` would both print
`a+b-c` — two different trees, one string.  `Nat` subtraction truncates, so at `b = 0` the readings
are `a` and `a-1`: a wire index off by one, invisible in the printed circuit.  The
`FormalRV/QParamSpec/` round-trip harness relies on this to read the library back. -/
def _root_.FormalRV.Symbolic.NExpr.prettyP (paren : Bool) : FormalRV.Symbolic.NExpr → String
  | .var s   => s
  | .lit n   => toString n
  -- NO `+ 0` / `0 +` SIMPLIFICATION.  It was display-only and it made `x+0` and `x` print
  -- identically — harmless arithmetically (0 is a unit) but it broke faithful round-tripping:
  -- `FormalRV/QParamSpec/`'s harness could not read `encodeAdapter` back, because its index really is
  -- `… + 0`.  A printer that hides structure misleads its reader; the extra `+0` is the price.
  -- (The simplification pass of plan §3.7 re-spells the TREE before printing; the printer itself
  -- stays faithful.)
  | .add a b => (if paren then "(" else "") ++ a.prettyP false ++ "+" ++ b.prettyP b.isAddSub ++ (if paren then ")" else "")
  | .sub a b => (if paren then "(" else "") ++ a.prettyP false ++ "-" ++ b.prettyP b.isAddSub ++ (if paren then ")" else "")
  -- ALWAYS PARENTHESISED: a conditional has the lowest precedence here, so an unbracketed
  -- `if … then … else …` inside a `+` would re-associate on the way back in.
  | .ifLt x y a b =>
      "(if " ++ x.prettyP false ++ " < " ++ y.prettyP false ++ " then " ++ a.prettyP false
        ++ " else " ++ b.prettyP false ++ ")"
  | .mul a b => (if paren then "(" else "") ++ a.prettyP true ++ "·" ++ b.prettyP true ++ (if paren then ")" else "")
  | .div a b => (if paren then "(" else "") ++ a.prettyP true ++ "/" ++ b.prettyP true ++ (if paren then ")" else "")
  | .pow a b => a.prettyP true ++ "^(" ++ b.prettyP false ++ ")"
  | .mod a b => (if paren then "(" else "") ++ a.prettyP true ++ " mod " ++ b.prettyP true ++ (if paren then ")" else "")
  | .idx n i => n ++ "[" ++ i.prettyP false ++ "]"
  -- The `.qec` layer's exact table maximum, in the spelling `Gexpr.pp` gives it; the program
  -- reader never builds one, so this arm exists for exhaustiveness and for `tablemax` columns
  -- that travel through the shared carrier.
  | .tableMax n b => "tablemax(" ++ n ++ ", " ++ b.prettyP false ++ ")"
  -- THE SURFACE SPELLING OF §6, AND IT ROUND-TRIPS.  A `lit 1` stride prints as the CONTIGUOUS
  --   form `c[lo, hi)` — which is what the parser builds it from — so re-reading the printed text
  --   gives back this very node.  Any other stride prints the `: s` it carries.
  --   `c[e]` prints as `c[e, e+1)`: the single-slot spelling is SUGAR the parser expands (§6
  --   gives the three forms one meaning), so there is no third node to print it back from.
  | .recBand lo hi st =>
      "c[" ++ lo.prettyP false ++ ", " ++ hi.prettyP false
        ++ (match st with | .lit 1 => "" | _ => " : " ++ st.prettyP false) ++ ")"

/- The other names are bare tokens at `max` precedence: ordinary application supplies the
   arguments, so `es.map GExpr.prettyP`-style partial uses parse as before. -/
syntax:max "GExpr.prettyP" : term
macro_rules | `(GExpr.prettyP) => `(FormalRV.Symbolic.NExpr.prettyP)

/-- Render an index expression in the program dialect (with correct operator precedence).
A real declaration with a `GExpr`-typed binder, NOT a token: the `.qec` layer has its own
`IdxExpr.pretty` (another dialect), so `e.pretty` resolves on a term typed `GExpr`, and on a
subterm typed `NExpr` it fails loudly and is qualified by hand rather than picking a dialect. -/
def GExpr.pretty (e : GExpr) : String := FormalRV.Symbolic.NExpr.prettyP false e

/-! ### Scope checking — a typo must not silently read as qubit 0 -/

/-- Free variables of a parameter expression. -/
def _root_.FormalRV.Symbolic.NExpr.freeVars (bound : List String) : FormalRV.Symbolic.NExpr → List String
  | .var s   => if bound.contains s then [] else [s]
  | .lit _   => []
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b =>
      a.freeVars bound ++ b.freeVars bound
  | .idx _ i => i.freeVars bound
  | .ifLt x y a b =>
      x.freeVars bound ++ y.freeVars bound ++ a.freeVars bound ++ b.freeVars bound
  | .tableMax _ b => b.freeVars bound
  -- NO RESERVED NAME IS REPORTED HERE.  A `recBand` reads its contents from the `ArrEnv` key
  --   `recRegsArr`, not from a VARIABLE, so the three sub-expressions are the whole of what this
  --   node can name.  `arrSyms` is where the reserved key is declared.
  | .recBand lo hi st => lo.freeVars bound ++ hi.freeVars bound ++ st.freeVars bound

syntax:max "GExpr.freeVars" : term
macro_rules | `(GExpr.freeVars) => `(FormalRV.Symbolic.NExpr.freeVars)

/-- Array parameters referenced by a parameter expression. -/
def _root_.FormalRV.Symbolic.NExpr.arrSyms : FormalRV.Symbolic.NExpr → List String
  | .var _ | .lit _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => a.arrSyms ++ b.arrSyms
  | .idx n i => n :: i.arrSyms
  | .ifLt x y a b => x.arrSyms ++ y.arrSyms ++ a.arrSyms ++ b.arrSyms
  -- a table maximum reads the table exactly as `.idx` does
  | .tableMax n b => n :: b.arrSyms
  -- THE RESERVED KEY IS REPORTED, exactly as `.idx` reports its array's name.  `eval` reads
  --   `aenv` at `recRegsArr`, so an arm that hid that would make `gexpr_eval_congr`
  --   (`ArrEnvIrrelevance.lean`: `arrSyms = [] → eval is `ArrEnv`-independent) FALSE.
  --   The scope check that refuses an UNDECLARED array must skip it — see
  --   `QParamSpec/Parser.lean` §checkFile, where it is filtered by name.
  | .recBand lo hi st => FormalRV.Symbolic.recRegsArr :: (lo.arrSyms ++ hi.arrSyms ++ st.arrSyms)

syntax:max "GExpr.arrSyms" : term
macro_rules | `(GExpr.arrSyms) => `(FormalRV.Symbolic.NExpr.arrSyms)

/-- Capture-free substitution of parameters in an index expression. -/
def _root_.FormalRV.Symbolic.NExpr.subst (σ : List (String × FormalRV.Symbolic.NExpr)) :
    FormalRV.Symbolic.NExpr → FormalRV.Symbolic.NExpr
  | .var s   => match σ.find? (fun p => p.1 == s) with | some p => p.2 | none => .var s
  | .lit n   => .lit n
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)
  | .div a b => .div (a.subst σ) (b.subst σ)
  | .pow a b => .pow (a.subst σ) (b.subst σ)
  | .mod a b => .mod (a.subst σ) (b.subst σ)
  | .idx n i => .idx n (i.subst σ)
  | .ifLt x y a b => .ifLt (x.subst σ) (y.subst σ) (a.subst σ) (b.subst σ)
  | .tableMax n b => .tableMax n (b.subst σ)
  | .recBand lo hi st => .recBand (lo.subst σ) (hi.subst σ) (st.subst σ)

syntax:max "GExpr.subst" : term
macro_rules | `(GExpr.subst) => `(FormalRV.Symbolic.NExpr.subst)

/-- The inductive's own `noConfusion`, under the name the layer's proofs cite. -/
noncomputable abbrev GExpr.noConfusion := @FormalRV.Symbolic.NExpr.noConfusion

/-- Predicates over PARAMETERS (not qubit values): the repo's gadget definitions branch on the bits
    of a constant (`cond (c.testBit n) …`) and on `c = 0`, so the language must express that. -/
inductive GPred where
  /-- Bit `n` of the constant `c` is set. -/
  | testBit (c n : GExpr)
  /-- The parameter is zero. -/
  | isZero (e : GExpr)
  /-- The parameter is NONZERO — the generic compile-time branch (`nonzero (sub b a)` is `a < b`). -/
  | nonzero (e : GExpr)
deriving Repr, DecidableEq

/-- Evaluate a parameter predicate. -/
def GPred.eval (env : VarEnv) (aenv : ArrEnv := []) : GPred → Bool
  | .testBit c n => (c.eval env aenv).testBit (n.eval env aenv)
  | .isZero e    => e.eval env aenv == 0
  | .nonzero e   => e.eval env aenv != 0

/-- Render a parameter predicate. -/
def GPred.pretty : GPred → String
  | .testBit c n => "bit " ++ n.pretty ++ " of " ++ c.pretty
  | .isZero e    => e.pretty ++ " = 0"
  | .nonzero e   => e.pretty ++ " ≠ 0"

/-- Free variables of a parameter predicate. -/
def GPred.freeVars (bound : List String) : GPred → List String
  | .testBit c n => c.freeVars bound ++ n.freeVars bound
  | .isZero e | .nonzero e => e.freeVars bound

/-- Array parameters referenced by a parameter predicate. -/
def GPred.arrSyms : GPred → List String
  | .testBit c n => c.arrSyms ++ n.arrSyms
  | .isZero e | .nonzero e => e.arrSyms

/-! ## §1b. WIRE MAPS — where a callee's local wires land in the caller's wire space

A PLACEMENT IS A MAP, NOT AN OFFSET.  `Circ.embed` places a circuit at a CONTIGUOUS offset;
that is ONE map (`MapExpr.shift`) and it cannot express `pair(x,y)` — the bit-reversal swap of the
inverse QFT — or `stride(s,a)` — the MeasAdder interleave — at all.  So `Circ.call` carries a
`MapExpr` FIELD (§2): the call site says exactly where the callee's local wires go, and
`Circ.place` COMPOSES maps instead of re-deriving an offset.  `shift` gets no privileged syntax.

WHY THE PLACEMENT CANNOT LIVE IN `args`.  A gadget call's arguments are NOT uniformly wire
indices: `call "MAJ" [q+2k, q+2k+1, q+2k+2]` passes three WIRES while `call "modMulConst"
[bits, N, a]` passes a width, a modulus and a residue.  Nothing in the argument list distinguishes
them, so remapping the arguments would corrupt the constants and not remapping them would leave the
wires unplaced.  With the map on the NODE, `args` is parameters-only and remapping a call is
composition of two maps with no traversal of `args` at all. -/

/-- The bound LOCAL INDEX of a wire map: `shift(a)` is `gen (add (var a) (var #i))`.  A map body is
    an ordinary `GExpr`, so map application is `GExpr.subst` and no new expression language exists.
    `#` cannot occur in a surface identifier, so `#i` is unforgeable from program text. -/
def idxVar : String := "#i"

/-- The unit's record base — the absolute wire where its classical band `c[0]` lives.

`Circ` has no width field: the `[q: …]` header reaches Lean only on the spec side, as
`SpecBlock.qWidth`, and `blockCtx` turns it into `Ctx.rbase`.  This key lets the lowering write
`c[j]` at `rbase + j`, the wire `eventProb` reads, instead of the raw index `j`; otherwise a
measurement with `cb = 0` (as in `Shor.prog`'s `measurePhase(m, 0, rec, 0)`) writes its outcome
onto wire `0` and a later reset erases it.

A free name evaluates to `0` (`GExpr.eval`'s `.var` arm is `getD 0`), so a program that does not
set this key lowers with record base `0`; `Grover` writes the absolute `(rec+n)+i` itself, and
both conventions are accepted.

`#` cannot occur in a surface identifier, so `#rbase` is unforgeable from program text — the same
guarantee `idxVar` relies on. -/
def recBaseVar : String := "#rbase"

/-- the record base in force, `0` when the caller sets none. -/
def recBaseOf (env : VarEnv) (aenv : ArrEnv := []) : Nat := (GExpr.var recBaseVar).eval env aenv

/-- **Structurally closed**: no variables, no array parameters.  Conservative on purpose (an `idx`
    node is rejected outright), and structural so `closedE_eval` is a four-line induction.  A
    `table` map may only be applied to a closed index expression — see `MapExpr`. -/
def closedE : GExpr → Bool
  | .var _ => false
  | .lit _ => true
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => closedE a && closedE b
  | .idx _ _ => false
  | .ifLt x y a b => closedE x && closedE y && closedE a && closedE b
  -- a table maximum reads a table, as `.idx` does
  | .tableMax _ _ => false
  -- A RECORD BAND IS NEVER CLOSED, for the reason `.idx` is not: it READS AN ENVIRONMENT (the
  --   reserved `recRegsArr` key), so it does NOT mean the same thing in every one.
  | .recBand _ _ _ => false

/-- A closed expression means the same thing in every environment. -/
theorem closedE_eval : ∀ (e : GExpr), closedE e = true →
    ∀ (env : VarEnv) (aenv : ArrEnv), e.eval env aenv = e.eval [] [] := by
  intro e
  induction e with
  | var s => intro h; simp [closedE] at h
  | lit n => intro _ env aenv; rfl
  | add a b iha ihb =>
      intro h env aenv
      simp only [closedE, Bool.and_eq_true] at h
      simp only [nexpr_eval, iha h.1 env aenv, ihb h.2 env aenv]
  | sub a b iha ihb =>
      intro h env aenv
      simp only [closedE, Bool.and_eq_true] at h
      simp only [nexpr_eval, iha h.1 env aenv, ihb h.2 env aenv]
  | mul a b iha ihb =>
      intro h env aenv
      simp only [closedE, Bool.and_eq_true] at h
      simp only [nexpr_eval, iha h.1 env aenv, ihb h.2 env aenv]
  | div a b iha ihb =>
      intro h env aenv
      simp only [closedE, Bool.and_eq_true] at h
      simp only [nexpr_eval, iha h.1 env aenv, ihb h.2 env aenv]
  | pow a b iha ihb =>
      intro h env aenv
      simp only [closedE, Bool.and_eq_true] at h
      simp only [nexpr_eval, iha h.1 env aenv, ihb h.2 env aenv]
  | mod a b iha ihb =>
      intro h env aenv
      simp only [closedE, Bool.and_eq_true] at h
      simp only [nexpr_eval, iha h.1 env aenv, ihb h.2 env aenv]
  | idx n i ih => intro h; simp [closedE] at h
  | tableMax n b ih => intro h; simp [closedE] at h
  | recBand lo hi st _ _ _ => intro h; simp [closedE] at h
  | ifLt x y a b ihx ihy iha ihb =>
      intro h env aenv
      simp only [closedE, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hx, hy⟩, ha⟩, hb⟩ := h
      simp only [nexpr_eval, ihx hx env aenv, ihy hy env aenv, iha ha env aenv, ihb hb env aenv]

/-- A map body, in the bound local index `#i`.

    Two shapes, not three: an affine map like `shift(a)` or `stride(s,a)` is a `gen` whose shape a
    checker recognises rather than a constructor of its own.

    `pair(x,y)` is expressible as `gen (ifLt #i 1 x y)`.  `table` exists because it is the shape
    the affine checker recognises and because `apply` on it refuses a symbolic index, which a `gen`
    cannot do.  A `table` map may only be applied to a closed index expression; `apply` returns
    `none` otherwise rather than selecting entry 0. -/
inductive MapExpr where
  | gen (e : GExpr)
  | table (es : List GExpr)
deriving Repr, DecidableEq, Inhabited

namespace MapExpr

/-- Substitute the map's PARAMETERS (never `#i`, which is a binder here). -/
def subst (σ : List (String × GExpr)) : MapExpr → MapExpr
  | .gen e    => .gen (e.subst (σ.filter (fun p => p.1 != idxVar)))
  | .table es => .table (es.map (fun e => e.subst (σ.filter (fun p => p.1 != idxVar))))

/-- Free variables of a map body (`#i` is bound). -/
def freeVars (bound : List String) : MapExpr → List String
  | .gen e    => e.freeVars (idxVar :: bound)
  | .table es => (es.map (fun e => e.freeVars bound)).flatten

/-- Freeze the caller's scalar parameters before a placement enters a callee's binders.
The map's local index remains symbolic, so parametric wire maps retain their structure. -/
def freeze (env : VarEnv) (aenv : ArrEnv) (m : MapExpr) : MapExpr :=
  m.subst ((m.freeVars []).map (fun v ↦ (v, GExpr.lit ((GExpr.var v).eval env aenv))))

/-- Array parameters a map body references. -/
def arrSyms : MapExpr → List String
  | .gen e    => e.arrSyms
  | .table es => (es.map GExpr.arrSyms).flatten

/-- **Apply the map to a local wire expression** — `GExpr.subst`, reused verbatim for `gen`.
    `none` means a `table` met a wire expression that is not closed. -/
def apply : MapExpr → GExpr → Option GExpr
  | .gen e,    a => some (e.subst [(idxVar, a)])
  | .table es, a =>
      if closedE a then
        match es[a.eval [] []]? with
        | some e => some e
        | none   => none
      else none

/-- Reference meaning of a map: local index ↦ global wire. -/
def evalAt (env : VarEnv) (aenv : ArrEnv) : MapExpr → Nat → Nat
  | .gen e,    i => e.eval ((idxVar, i) :: env) aenv
  | .table es, i => match es[i]? with
                    | some e => e.eval env aenv
                    | none   => 0

/-- Render. -/
def pretty : MapExpr → String
  | .gen e    => "i ↦ " ++ e.pretty
  | .table es => "[" ++ String.intercalate ", " (es.map GExpr.pretty) ++ "]"

/-- **THE IDENTITY PLACEMENT** — `i ↦ i`.  Every call that is not deliberately placed carries this,
    written out: there is no default and no shim, so a call whose placement was never considered is
    visible in the source rather than absent from it. -/
protected def idM : MapExpr := .gen (.var idxVar)

/-- The identity placement is a fixed point of parameter substitution, for every `σ`. -/
theorem subst_idM (σ : List (String × GExpr)) : MapExpr.subst σ MapExpr.idM = MapExpr.idM := by
  simp only [MapExpr.idM, MapExpr.subst, FormalRV.Symbolic.NExpr.subst]
  have : (σ.filter (fun p ↦ p.1 != idxVar)).find? (fun p ↦ p.1 == idxVar) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
    simpa using hp.2
  rw [this]

/-- `shift(a)(i) = a + i` — the contiguous placement, ONE map among many.  This is exactly what
    `Circ.embed a` does to a GROUND circuit, and `place_shift_is_wireShift` proves it. -/
def shift (a : GExpr) : MapExpr := .gen (.add a (.var idxVar))

/-- `pair(x,y)(i) = if i = 0 then x else y` — the bit-reversal swap's placement. -/
def pair (x y : GExpr) : MapExpr := .table [x, y]

/-- `stride(s,a)(i) = s·i + a` — the interleaved layout. -/
def stride (s a : GExpr) : MapExpr := .gen (.add (.mul s (.var idxVar)) a)

/-- Is this SYNTACTICALLY the identity `i ↦ #i`?  Deliberately syntactic and not an analysis: it is
    read on a `rfl` path (`expand1`), and `isId_apply` proves the one fact it is used for. -/
def isId : MapExpr → Bool
  | .gen (.var s) => s == idxVar
  | _             => false

theorem idm_isId : (MapExpr.gen (GExpr.var "#i")).isId = true := rfl

/-- Compose a table entrywise through an outer map. -/
private def compTable (o : MapExpr) : List GExpr → Option (List GExpr)
  | []      => some []
  | e :: es => match o.apply e, compTable o es with
               | some e', some es' => some (e' :: es')
               | _,       _        => none

/-- **COMPOSITION, outer-then-inner**: `comp o i` is the map `x ↦ o (i x)`.  This is what makes a
    placement compose instead of an offset accumulate — it is `apply` on the inner map's BODY with
    `#i` left free, so there is no new function here. -/
def comp (o : MapExpr) : MapExpr → Option MapExpr
  | .gen e    => (o.apply e).map MapExpr.gen
  | .table es => (compTable o es).map MapExpr.table

/-! ### `comp` through a `gen` outer map is TOTAL

`comp` returns `Option` because a `table` OUTER map has no entry at a symbolic index.  A `gen`
outer map — and `shift o` is one — never fails, so a normaliser that post-composes a shift needs no
fallback and therefore cannot silently drop a placement.  That is proved here rather than assumed:
`Circ.place`'s `embed` arm and `FormalRV/QParamSpec/Core/Programs2.wireShiftC` both rely on it. -/

private theorem compTable_gen_isSome (e : GExpr) : ∀ (es : List GExpr),
    (compTable (MapExpr.gen e) es).isSome = true := by
  intro es
  induction es with
  | nil => rfl
  | cons a as ih =>
      cases hc : compTable (MapExpr.gen e) as with
      | none   => rw [hc] at ih; exact absurd ih (by simp)
      | some l => simp [compTable, apply, hc]

/-- **Composition through a `gen` outer map always succeeds.** -/
theorem gen_comp_isSome (e : GExpr) : ∀ (m : MapExpr), ((MapExpr.gen e).comp m).isSome = true := by
  intro m
  cases m with
  | gen e' => rfl
  | table es =>
      have ih := compTable_gen_isSome e es
      cases hc : compTable (MapExpr.gen e) es with
      | none   => rw [hc] at ih; exact absurd ih (by simp)
      | some l => simp [comp, hc]

/-- **Post-compose a SHIFT, TOTALLY.**  `shift o` is a `gen` map, so `gen_comp_isSome` discharges
    the `Option` and no fallback exists to drop the placement into. -/
def shiftAfter (o : GExpr) (m : MapExpr) : MapExpr :=
  ((MapExpr.shift o).comp m).get (gen_comp_isSome _ m)

end MapExpr

end FormalRV.Shor.Program.GateLang
