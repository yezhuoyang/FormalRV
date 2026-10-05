/-
  FormalRV.Shor.Program.GateLang — THE general parametric quantum-circuit language.

  This is the definitional substrate (ARCHITECTURE.md §3): Shor's algorithm and its gadgets are
  DEFINED as programs in this language — the frozen spec — and the correctness proof operates on
  them through the `applyNat` semantics below. Nothing is defined twice; there is no "old circuit
  + prove-equal" — the program here IS the definition.

  General / reusable by design — it must express not only vanilla Shor but the (more complex, but
  clearly defined) gadgets of Gidney–Ekerå 2021 and Gidney 2025:
    * elementary reversible gates  X / CX(=CNOT) / CCX(=Toffoli)
    * measurement-and-reset        `mz`   (for the measured / uncompute circuits)
    * named primitives             `prim` (e.g. "QFTinv" — a defined unitary kept abstract, NOT an
                                    arbitrary-unitary escape hatch)
    * controlled blocks            `ctrl`
    * first-class loops + seq + skip, all over symbolic index expressions `GExpr`.

  Semantics: `applyNat` is the basis-state (reversible + measure-reset) denotation — enough to
  DEFINE and prove the arithmetic gadgets. The full superposition/QFT semantics (for the QPE success
  bound) is a separate matrix-level denotation over the same syntax (future layer).
-/
import FormalRV.Core.Gate

import FormalRV.Core.Symbolic.NExpr
import FormalRV.Core.Symbolic.EvalSimpCore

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

/-- Symbolic index/parameter expressions.  ★ **`GExpr` IS THE ONE CARRIER**
`FormalRV.Symbolic.NExpr` (`docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §9): the constructors
`var lit add sub mul div pow mod idx ifLt recBand` are its, re-exported below so that `GExpr.var`,
`.idx n i` in a pattern and `e.pretty` keep resolving; `tableMax` (the `.qec` layer's exact table
maximum) is the one constructor this layer never wrote and now must handle in an exhaustive match.
The docstrings of the constructors — why `ifLt` is the one conditional, why `recBand` reads the
reserved `ArrEnv` key — are on the inductive itself.

★★ **THE LAYER'S METHOD NAMES ARE TOKENS, NOT DECLARATIONS.**  `GExpr.eval`, `GExpr.subst`,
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
restricted `open … (GExpr)`).  ⚠ The binders are typed `GExpr`, not `NExpr`: field notation on a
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
    array parameters, an array environment — which defaults to empty).  ★ THE ONE EVALUATOR,
    `FormalRV.Symbolic.NExpr.eval`; this is its name in the program layer. -/
/- ⚠ The evaluator has an optional parameter, so its token is the APPLIED form only: a bare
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

⚠⚠ THE RIGHT OPERAND OF `+`/`-` MUST BE PARENTHESIZED WHEN IT IS ITSELF `+`/`-`.
`+`/`-` read LEFT-associatively, so without this `add a (sub b c)` and `sub (add a b) c` BOTH
printed `a+b-c` — two different trees, one string.  That is not cosmetic: `Nat` subtraction
TRUNCATES, so at `b = 0` the readings are `a` and `a-1`.  A wire index silently off by one, and
invisible in the printed circuit.

Found 2026-08-14 by the `FormalRV/QParamSpec/` round-trip harness, which could not read the shipped library
back.  The sibling index language already did this correctly — see
`FormalRV/QEC/Parametric/RenderCheck.lean:185-186`, pinning `A - (t + 1)` against `A - t + 1`. -/
def _root_.FormalRV.Symbolic.NExpr.prettyP (paren : Bool) : FormalRV.Symbolic.NExpr → String
  | .var s   => s
  | .lit n   => toString n
  -- ⚠ NO `+ 0` / `0 +` SIMPLIFICATION.  It was display-only and it made `x+0` and `x` print
  -- identically — harmless arithmetically (0 is a unit) but it broke faithful round-tripping:
  -- `FormalRV/QParamSpec/`'s harness could not read `encodeAdapter` back, because its index really is
  -- `… + 0`.  A printer that hides structure misleads its reader; the extra `+0` is the price.
  -- (The simplification pass of plan §3.7 re-spells the TREE before printing; the printer itself
  -- stays faithful.)
  | .add a b => (if paren then "(" else "") ++ a.prettyP false ++ "+" ++ b.prettyP b.isAddSub ++ (if paren then ")" else "")
  | .sub a b => (if paren then "(" else "") ++ a.prettyP false ++ "-" ++ b.prettyP b.isAddSub ++ (if paren then ")" else "")
  -- ⚠ ALWAYS PARENTHESISED: a conditional has the lowest precedence here, so an unbracketed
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
  -- ★ THE SURFACE SPELLING OF §6, AND IT ROUND-TRIPS.  A `lit 1` stride prints as the CONTIGUOUS
  --   form `c[lo, hi)` — which is what the parser builds it from — so re-reading the printed text
  --   gives back this very node.  Any other stride prints the `: s` it carries.
  --   ⚠ `c[e]` prints as `c[e, e+1)`: the single-slot spelling is SUGAR the parser expands (§6
  --   gives the three forms one meaning), so there is no third node to print it back from.
  | .recBand lo hi st =>
      "c[" ++ lo.prettyP false ++ ", " ++ hi.prettyP false
        ++ (match st with | .lit 1 => "" | _ => " : " ++ st.prettyP false) ++ ")"

/- The other names are bare tokens at `max` precedence: ordinary application supplies the
   arguments, so `es.map GExpr.prettyP`-style partial uses parse as before. -/
syntax:max "GExpr.prettyP" : term
macro_rules | `(GExpr.prettyP) => `(FormalRV.Symbolic.NExpr.prettyP)

/-- Render an index expression in the program dialect (with correct operator precedence).
⚠ A real declaration with a `GExpr`-typed binder, NOT a token: the `.qec` layer has its own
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
  -- ⚠ NO RESERVED NAME IS REPORTED HERE.  A `recBand` reads its contents from the `ArrEnv` key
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
  -- ★★ THE RESERVED KEY IS REPORTED, exactly as `.idx` reports its array's name.  `eval` reads
  --   `aenv` at `recRegsArr`, so an arm that hid that would make `gexpr_eval_congr`
  --   (`ArrEnvIrrelevance.lean`: `arrSyms = [] → eval is `ArrEnv`-independent) FALSE.
  --   ⚠ The scope check that refuses an UNDECLARED array must skip it — see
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

★★ A PLACEMENT IS A MAP, NOT AN OFFSET.  `Circ.embed` places a circuit at a CONTIGUOUS offset;
that is ONE map (`MapExpr.shift`) and it cannot express `pair(x,y)` — the bit-reversal swap of the
inverse QFT — or `stride(s,a)` — the MeasAdder interleave — at all.  So `Circ.call` carries a
`MapExpr` FIELD (§2): the call site says exactly where the callee's local wires go, and
`Circ.place` COMPOSES maps instead of re-deriving an offset.  `shift` gets no privileged syntax.

⚠ WHY THE PLACEMENT CANNOT LIVE IN `args`.  A gadget call's arguments are NOT uniformly wire
indices: `call "MAJ" [q+2k, q+2k+1, q+2k+2]` passes three WIRES while `call "modMulConst"
[bits, N, a]` passes a width, a modulus and a residue.  Nothing in the argument list distinguishes
them, so remapping the arguments would corrupt the constants and not remapping them would leave the
wires unplaced.  With the map on the NODE, `args` is parameters-only and remapping a call is
composition of two maps with no traversal of `args` at all. -/

/-- The bound LOCAL INDEX of a wire map: `shift(a)` is `gen (add (var a) (var #i))`.  A map body is
    an ordinary `GExpr`, so map application is `GExpr.subst` and no new expression language exists.
    `#` cannot occur in a surface identifier, so `#i` is unforgeable from program text. -/
def idxVar : String := "#i"

/-- ★★★★★★ **THE UNIT'S RECORD BASE** — the absolute wire where its classical band `c[0]` lives.

⚠⚠ **WHY THIS EXISTS (2026-08-31).**  `Circ` has NO width field: the `[q: …]` header reaches Lean
only on the SPEC side, as `SpecBlock.qWidth`, and `blockCtx` turns it into `Ctx.rbase`.  So the
lowering had no way to know where `c[j]` lives and wrote it at the RAW index `j` — while
`eventProb` reads it at `rbase + j`.  Two conventions for the same band.

★ `Shor.prog` is where that became a live defect: `measurePhase(m, 0, rec, 0)` passes `cb = 0`,
so the lowered cell was `Com.meas 0 (X 0) cskip ⨾ Com.meas 0 (X 0) cskip` — it measured wire `0`,
reset it, then measured the now-zero wire.  **The outcome was written onto the wire being reset and
then erased.**  `specTriple` could not see it (the `ensures` is `|0⟩`, which the broken circuit DOES
satisfy); only the `outcomes` column says the record holds the answer, and that column is never
proved anywhere.

★ A FREE NAME EVALUATES TO `0` (`GExpr.eval`'s `.var` arm is `getD 0`), so a program that does not
set this key lowers EXACTLY as before — `Grover`, which hand-compensates by writing the absolute
`(rec+n)+i` itself, is unaffected.  ⚠ That hand-compensation is now redundant and should migrate to
the 0-based form in its own step; until it does, the two conventions coexist by design.

⚠ `#` cannot occur in a surface identifier, so `#rbase` is unforgeable from program text — the same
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
  -- ⚠ A RECORD BAND IS NEVER CLOSED, for the reason `.idx` is not: it READS AN ENVIRONMENT (the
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

/-- A map BODY, in the bound local index `#i`.

    TWO shapes, not three: an affine map like `shift(a)` or `stride(s,a)` is a `gen` whose shape a
    checker RECOGNISES rather than a constructor of its own.

    ⚠ DOCSTRING CORRECTED 2026-08-17.  This used to say `table` exists "because
    `pair(x,y)(i) = if i = 0 then x else y` is NOT a `GExpr` — `GExpr` has no conditional".  `GExpr`
    NOW HAS ONE (`ifLt`), so `pair` is expressible as `gen (ifLt #i 1 x y)`.  `table` is kept
    because it is the shape the affine checker RECOGNISES and because `apply` on it REFUSES a
    symbolic index loudly, which a `gen` cannot do.  A `table` map
    may only be applied to a CLOSED index expression; `apply` returns `none` otherwise rather than
    silently selecting entry 0. -/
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

/-- The general parametric quantum-circuit language. Directly recursive ⇒ `Repr` derives.

    Eighteen constructors. The reversible leaves (`X`/`CX`/`CCX`) mirror the repo's `Gate` IR
    exactly; `H`/`Rz` are the quantum extension; `measure`/`cif` are measurement and classical
    feed-forward (so Gidney's measured uncompute is expressible as what it physically is);
    `prim` is a NAMED defined unitary; the rest is structure. -/
inductive Circ where
  /-- No-op. -/
  | skip
  /-- Pauli-X (NOT) on qubit `q`. -/
  | X (q : GExpr)
  /-- CNOT: control `a`, target `b`. -/
  | CX (a b : GExpr)
  /-- Toffoli: controls `a`,`b`, target `c`. -/
  | CCX (a b c : GExpr)
  /-- Hadamard. The only gate with no basis-state meaning (`basisDefined` rejects it). -/
  | H (q : GExpr)
  /-- Diagonal rotation: phase `exp(-i·π/2^k)` on `|1⟩`. `k = 0` is `Z`. -/
  | Rz (q : GExpr) (k : GExpr)
  /-- Measure qubit `q` INTO classical bit `c`. -/
  | measure (q c : GExpr)
  /-- Classical feedback: run `body` if classical bit `c` is set. -/
  | cif (c : GExpr) (body : Circ)
  /-- A NAMED primitive unitary with parameters (e.g. `prim "QFTinv" [m]`). Auditable — it names a
      defined unitary; it is NOT an arbitrary-function escape hatch. Every guard
      (`basisDefined`, `reverseOk`, `cost?`, `toGate?`) REFUSES it, so it can never read as a
      silent identity or a silent zero cost. -/
  | prim (name : String) (args : List GExpr)
  /-- A call to a GADGET defined in the gadget environment, WITH ITS PLACEMENT
      (e.g. `call "cAddModN" [bits,q,N,c,…] MapExpr.idM`).  Keeps programs readable at gadget
      level; `expand` inlines it to elementary gates, applying `place` to the inlined body.

      ★★ `place` IS MANDATORY AND HAS NO DEFAULT.  A defaulted field or a `def`-shim would keep
      every existing `.call n args` PATTERN compiling while silently narrowing it to the identity
      placement — and the tree has catch-all arms (`Circ.noCall`'s `| _ => true`,
      `Circ.classicalOK`, `Circ.basisDefined`, `Circ.reverseOk`) that would then certify a PLACED
      call as "fully expanded to primitives".  With no default every stale site is a hard error.

      ★ THIS IS WHAT LETS AN OPAQUE CALL BE PLACED AT ALL.  A map is otherwise realised by
      SUBSTITUTING into the callee's body; an un-expanded call has no body here, so before this
      field the only placement an un-expanded call admitted was the identity. -/
  | call (name : String) (args : List GExpr) (place : MapExpr)
  /-- `body`, all controlled by qubit `control`. -/
  | ctrl (control : GExpr) (body : Circ)
  /-- **Register embedding**: run `body` with every qubit index shifted up by `off`. This is the
      first-class counterpart of the repo's `Gate.shift`, and is what lets a gadget be written once
      at base 0 and then placed anywhere — so gadgets need no `off` parameter. -/
  | embed (off : GExpr) (body : Circ)
  /-- Branch on a PARAMETER predicate (structure depends on the constant, not on qubit values). -/
  | ite (cond : GPred) (thenB elseB : Circ)
  /-- Sequential composition. -/
  | seq (a b : Circ)
  /-- `for loopVar in lo ..< hi do body` — ACCUMULATE shape when translated to `Gate`:
      `((I ; cell₀) ; cell₁) ; …` (the repo's `aux (k+1) = seq (aux k) (cell k)` idiom). -/
  | forRange (loopVar : String) (lo hi : GExpr) (body : Circ)
  /-- Same loop, HEAD-FIRST shape when translated to `Gate`: `cell₀ ; (cell₁ ; (… ; I))`
      (the repo's `chain (n+1) q = seq (cell q) (chain n (q+2))` idiom). Identical in action. -/
  | forRangeH (loopVar : String) (lo hi : GExpr) (body : Circ)
  /-- `for loopVar = hi-1 down to 0 do body` — DESCENDING. Lets a descending chain keep an
      `hi`-independent body (`cell (q+2·k)`) instead of encoding the direction as `hi-1-k`
      arithmetic. Accumulate shape when translated. -/
  | forRangeDown (loopVar : String) (hi : GExpr) (body : Circ)
  /-- ★★ **RECORD-PARITY GUARD** — `when ⊕ v < n . (c[rec] ∧ cond): body`
      (`docs/design/RECORD_PARITY_GUARD.md`).  `v` is a binder over `rec`, `cond` and `body`.

      * **Meaning, per record.**  The body runs once for every `k < n` with `cond(k)` whose record
        `c[rec(k)]` reads 1 — exactly the lowering `forRange v 0 n (ite cond (cif rec body) skip)`,
        and every semantic arm below is that lowering written out.  For an INVOLUTIVE body that
        does not read `v` — the only bodies the surface parser admits — this is "run the body once
        iff `⊕_{k<n} (c[rec(k)] ∧ cond(k)) = 1`".
      * **Cost, once.**  `Circ.costN?` charges the body ONCE: the parity is classical and free,
        which is what the compiler emits (one `parity` step and one `when`).  That is the whole
        reason this is a constructor and not the derived form above, whose cost counts the body
        once per selected record.
      * **Elaboration** (`Circ.instantiate`) unrolls it to that per-record `cif` chain, so the
        elaborated form is the one every `cif` lemma already covers. -/
  | cifPar (v : String) (n : GExpr) (rec : GExpr) (cond : GPred) (body : Circ)
deriving Repr, DecidableEq

/-! ★★★ **THERE IS NO `inv` CONSTRUCTOR, AND ITS ABSENCE IS THE DESIGN.**

  There used to be one, carrying the docstring *"this must be a CONSTRUCTOR, not a function:
  reversal has to happen AFTER a gadget call is inlined, and the structural `Circ.reverse` cannot
  descend into an un-expanded `call`."*  The premise was true; the conclusion did not follow.
  Reversal does have to outlive inlining — but what has to survive is the DIRECTION OF A CALL, and
  a call already has a field that survives inlining: its NAME.  `!rev!g` is `g` run backwards, and
  `Circ.instantiate` resolves the direction exactly where the body arrives.  So the ordering the
  constructor deferred is now fixed BY CONSTRUCTION, and 122 merged + 192 standalone match arms —
  every one of them a chance to erase, mis-order, or silently forward a reversal — are simply gone.

  What this bought, concretely: `Circ.denote` used to ERASE `inv`; `toBaseCom` refused it;
  `lowerReadyUC` refused it; `costN?`/`costSymN`/`opSupports` needed a `revCostOk` guard to refuse
  the one body (`Rz`) whose adjoint they could not express.  A reversed CALL needs none of that —
  it is a call, and every walk already handles calls.

  The mechanism is `revMark` / `isRev` / `flipRev` / `Circ.callRev` in §8a below. -/

@[inherit_doc] infixr:25 " ⨾ " => Circ.seq

/-! ### Derived gates — definitions, not constructors -/

/-- `Z q` = `Rz q 0`. -/
def Circ.Z (q : GExpr) : Circ := .Rz q (.lit 0)
/-- `CZ a b` = `ctrl a (Rz b 0)`. -/
def Circ.CZ (a b : GExpr) : Circ := .ctrl a (.Rz b (.lit 0))
/-- Coherent controlled phase `-π/2^k`. -/
def Circ.cphase (a b k : GExpr) : Circ := .ctrl a (.Rz b k)
/-- CLASSICALLY controlled phase — the semi-classical QFT rung. -/
def Circ.cphaseC (c b k : GExpr) : Circ := .cif c (.Rz b k)
/-- Measure-and-reset: measure `q` into bit `c`, then flip `q` back if it read 1. Gidney's
    measured uncompute physically IS this; the reset is a consequence, not a primitive. -/
def Circ.mz (q : GExpr) : Circ := .seq (.measure q q) (.cif q (.X q))

/-- **Measure `q`, RECORD the outcome on `rec`, and reset `q`** — the recycling primitive.

    `Com` has no classical memory: `cif c` lowers to `Com.meas c …`, which measures WIRE `c`. So an
    outcome is readable later only if it is still on a wire. For a recycled wire it is not — the
    wire has been reset and reused — and a `cif` on a bare slot index then measures whatever data
    wire happens to sit at that index. Recording onto a fresh `rec` wire is what makes deferred
    feed-forward mean anything.

    Both branches are handled: on outcome 1, copy to `rec` and flip `q` back; on outcome 0, do
    nothing. Note the repo's own `recordResetBody` is `CNOT ; X` with NO measurement wrapper, so
    its `X` fires unconditionally and *sets* a wire that read 0 — this is the corrected form. -/
def Circ.mzRecord (q rec : GExpr) : Circ :=
  .seq (.measure q q) (.cif q (.seq (.CX q rec) (.X q)))

/-- ★★★ **MEASURE `q` INTO RECORD `rec`, AND RESET `q`** — what `Circ.mzRecord` was trying to be.

    Compare:
      `mzRecord q rec` = `measure q q ⨾ cif q (CX q rec ⨾ X q)`   -- measure into ITSELF, then COPY
      `mzInto   q rec` = `measure q rec ⨾ cif rec (X q)`          -- measure into the RECORD

    The `CX q rec` in the older form exists ONLY because the record was aliased to the qubit: the
    outcome landed on `q`, so it had to be copied somewhere durable before `q` was reset.  Now that
    `Circ.measure`'s second index is honoured by the lowering, the measurement writes `rec`
    directly and the copy is redundant — one fewer Clifford per released qubit, and the
    `rec = 0` degeneracy where `mzRecord` emitted the self-controlled `CX(0,0)` cannot arise.

    ⚠ THE RECORD MUST START AT |0>, and must not be written twice: a write is
    `rec := rec XOR outcome` (`GateLangLower.lean`, `.measure` arm), so one write assigns and two
    cancel.  `FormalRV/QParamSpec/Parser.lean`'s `checkFile` refuses a double write. -/
def Circ.mzInto (q rec : GExpr) : Circ :=
  .seq (.measure q rec) (.cif rec (.X q))

/-- ★★ **THE BODIES A RECORD PARITY LOWERS OVER** — one `X`, `CX`, `Rz` or singly-controlled `Rz`,
    each of which `toBaseCom` emits as ONE unitary leaf at every environment.  `Circ.toBaseCom`
    lowers a `cifPar` only over such a body, so a lowered parity always carries its body's
    lowering and its cost (`LoweringDomain.costN?_isSome_of_lowers`).  The surface admits the
    involutive subset — `X`, `Z`, `CX`, `CZ` — which is what makes the per-record product the
    parity (RECORD_PARITY_GUARD.md §2).  Head shapes only, so substitution and reversal keep it. -/
def Circ.parBody : Circ → Bool
  | .X _ | .CX _ _ | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | _ => false

/-- ★ **THE GROUND SELECTOR OF A RECORD PARITY** — the literal table `v ↦ rs[v - i]` (`0` past the
    end), read at the binder `v` only.  An elaborated parity carries its selected records and its
    0/1 selection as two such tables, so the node stays one node (charged once) while every
    per-record value is a literal. -/
def GExpr.parTable (v : String) : Nat → List Nat → GExpr
  | _, [] => .lit 0
  | i, r :: rs => .ifLt (.var v) (.lit (i + 1)) (.lit r) (GExpr.parTable v (i + 1) rs)


/-- Update a basis state at one qubit (core-only; keeps this module Mathlib-free). -/
def setBit (f : Nat → Bool) (q : Nat) (b : Bool) : Nat → Bool := fun i => if i = q then b else f i

/-- **Basis-state semantics** (the reversible fragment): how a program acts on a computational
    basis state `f : Nat → Bool`. This is the denotation the arithmetic-gadget proofs use.

    It has NO classical register and NO array environment, so five constructors are outside its
    domain and act as identity here: `prim` (meaning lives in the superposition/matrix layer),
    `H` (not diagonal), `measure`/`cif` (need the classical bits — use `Circ.denote`), `inv`
    (no meaning until `instantiate`), and `call` (no meaning until inlined). `Rz` is diagonal,
    so identity on bit values is its genuine action. `Circ.applyNatDefined` is the guard that
    says all of that is vacuous for a given program; index expressions are evaluated with an
    EMPTY `ArrEnv`, so `Circ.arrSyms c = []` is part of that guard. -/
def Circ.applyNat (env : List (String × Nat)) : Circ → (Nat → Bool) → (Nat → Bool)
  | .skip,       f => f
  | .X q,        f => setBit f (q.eval env) (!(f (q.eval env)))
  | .CX a b,     f => setBit f (b.eval env) (xor (f (b.eval env)) (f (a.eval env)))
  | .CCX a b c,  f => setBit f (c.eval env) (xor (f (c.eval env)) (f (a.eval env) && f (b.eval env)))
  | .H _,        f => f   -- NOT diagonal: no bit-value meaning; `applyNatDefined` rejects it
  | .Rz _ _,     f => f   -- diagonal: genuinely the identity on bit values
  | .measure _ _, f => f  -- classical bits are not in this state space; use `denote`
  | .cif _ _,    f => f   -- ditto
  | .cifPar _ _ _ _ _, f => f   -- ditto: a record parity reads classical bits
  | .prim _ _,   f => f
  | .call _ _ _,   f => f   -- a call has no meaning until inlined: semantics = `applyNat ∘ expand`
  | .ctrl c b,   f => if f (c.eval env) then b.applyNat env f else f
  | .embed o b,  f =>
      let d := o.eval env
      fun i => if d ≤ i then b.applyNat env (fun j => f (j + d)) (i - d) else f i
  | .ite p a b,  f => if p.eval env then a.applyNat env f else b.applyNat env f
  | .seq a b,    f => b.applyNat env (a.applyNat env f)
  | .forRange v lo hi b, f =>
      (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => b.applyNat ((v, lo.eval env + k) :: env) acc) f
  | .forRangeH v lo hi b, f =>
      (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => b.applyNat ((v, lo.eval env + k) :: env) acc) f
  | .forRangeDown v hi b, f =>
      ((List.range (hi.eval env)).reverse).foldl
        (fun acc k => b.applyNat ((v, k) :: env) acc) f

/-- Shift every qubit index of a `Gate` up by `off`. Mirrors the repo's `Gate.shift` (defined in the
    arithmetic layer, which this frozen module must not import — they are proved equal in `Equiv`). -/
def gateShift (off : Nat) : FormalRV.Framework.Gate → FormalRV.Framework.Gate
  | .I         => .I
  | .X q       => .X (off + q)
  | .CX a b    => .CX (off + a) (off + b)
  | .CCX a b c => .CCX (off + a) (off + b) (off + c)
  | .seq g h   => .seq (gateShift off g) (gateShift off h)

/-- **Translation into the repo's `Gate` IR** (the reversible fragment), TOTAL and therefore
    LOSSY. `forRange` builds the accumulate shape `((I ; cell₀) ; cell₁) ; …`, which is exactly
    how the repo's loop gadgets recurse (`aux (k+1) = seq (aux k) (cell k)`, `aux 0 = I`).

    Constructors with no `Gate` counterpart (`H`, `Rz`, `measure`, `cif`, `prim`, `inv`, an
    un-inlined `call`) map to `I`, and `ctrl` drops its control. That makes this function a
    convenience for the array-free reversible programs `Equiv` reasons about — it evaluates
    index expressions with an EMPTY `ArrEnv`, so it is only meaningful when `c.arrSyms = []`.
    **The sound path is `Circ.toGate?`**, which returns `none` on every one of those cases. -/
def Circ.toGate (env : List (String × Nat)) : Circ → FormalRV.Framework.Gate
  | .skip        => .I
  | .X q         => .X (q.eval env)
  | .CX a b      => .CX (a.eval env) (b.eval env)
  | .CCX a b c   => .CCX (a.eval env) (b.eval env) (c.eval env)
  | .H _         => .I
  | .Rz _ _      => .I
  | .measure _ _ => .I
  | .cif _ _     => .I
  | .prim _ _    => .I
  | .cifPar _ _ _ _ _ => .I
  | .call _ _ _    => .I
  | .ctrl _ b    => b.toGate env
  | .embed o b   => gateShift (o.eval env) (b.toGate env)
  | .ite p a b   => if p.eval env then a.toGate env else b.toGate env
  | .seq a b     => .seq (a.toGate env) (b.toGate env)
  | .forRange v lo hi b =>
      (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => .seq acc (b.toGate ((v, lo.eval env + k) :: env))) .I
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env - lo.eval env)).foldr
        (fun k acc => .seq (b.toGate ((v, lo.eval env + k) :: env)) acc) .I
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env)).reverse).foldl
        (fun acc k => .seq acc (b.toGate ((v, k) :: env))) .I

/-- Render a program to lines (structural; flattens `seq`, drops `skip`). -/
def Circ.render (ind : String) : Circ → List String
  | .skip        => []
  | .X q         => [ind ++ "X(" ++ q.pretty ++ ")"]
  | .CX a b      => [ind ++ "CX(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
  | .CCX a b c   => [ind ++ "CCX(" ++ a.pretty ++ ", " ++ b.pretty ++ ", " ++ c.pretty ++ ")"]
  | .H q         => [ind ++ "H(" ++ q.pretty ++ ")"]
  -- ⚠ `k.prettyP true`, not `k.pretty`: a compound angle index printed bare gives `-π/2^i-t`,
  -- which reads as `(2^i)-t`.  Same ambiguity class as `GExpr.prettyP`'s right operand.
  | .Rz q k      => [ind ++ "Rz(" ++ q.pretty ++ ", -π/2^" ++ k.prettyP true ++ ")"]
  | .measure q c => [ind ++ "measure(" ++ q.pretty ++ ") → c[" ++ c.pretty ++ "]"]
  | .cif c b     => (ind ++ "if c[" ++ c.pretty ++ "]:") :: Circ.render (ind ++ "  ") b
  | .cifPar v n c q b =>
      (ind ++ "when ⊕ " ++ v ++ " < " ++ n.pretty ++ " . (c[" ++ c.pretty ++ "] ∧ " ++ q.pretty ++ "):")
        :: Circ.render (ind ++ "  ") b
  | .prim n args => [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"]
  -- ⚠ THE PLACEMENT PRINTS.  `@ (i ↦ …)` is suppressed ONLY for the identity, which is the
  -- absence of a placement; every other map is written out, because a printer that hides where a
  -- gadget was put is the same defect class as `GExpr.prettyP`'s dropped `+ 0`.
  | .call n args m =>
      [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"
        ++ (if m.isId then "" else " @ (" ++ m.pretty ++ ")")]
  | .ctrl c b    => (ind ++ "controlled by qubit " ++ c.pretty ++ ":") :: Circ.render (ind ++ "  ") b
  | .embed o b   => (ind ++ "at offset " ++ o.pretty ++ ":") :: Circ.render (ind ++ "  ") b
  | .ite p a .skip => (ind ++ "if " ++ p.pretty ++ ":") :: Circ.render (ind ++ "  ") a
  | .ite p .skip b => (ind ++ "unless " ++ p.pretty ++ ":") :: Circ.render (ind ++ "  ") b
  | .ite p a b   => ((ind ++ "if " ++ p.pretty ++ ":") :: Circ.render (ind ++ "  ") a)
                      ++ ((ind ++ "else:") :: Circ.render (ind ++ "  ") b)
  | .seq a b     => Circ.render ind a ++ Circ.render ind b
  -- ⚠ `forH`, not `for`: `forRangeH` and `forRange` are DIFFERENT terms (head- vs tail-nested
  -- `seq`) and printed identically before 2026-08-14, so a printed circuit could not be read back.
  -- They are semantically equal (same unitary, same cost — proved in `FormalRV/QParamSpec/`), but a PRINTER
  -- must still distinguish them or the text is not a faithful record of the term.
  | .forRangeH v lo hi b =>
      (ind ++ "forH " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.render (ind ++ "  ") b
  | .forRangeDown v hi b =>
      (ind ++ "for " ++ v ++ " = " ++ hi.pretty ++ "-1 down to 0 do")
        :: Circ.render (ind ++ "  ") b
  | .forRange v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.render (ind ++ "  ") b

/-- Human-auditable rendering. -/
def Circ.pretty (c : Circ) : String := String.intercalate "\n" (c.render "")

/-! ## Gadget definitions: named, reusable, precisely defined sub-circuits.

A program stays READABLE by calling gadgets (`call "cAddModN" [...]`) while every gadget is
*defined* in a `GadgetEnv`. `expand` inlines calls down to elementary gates, so the readable
program and the fully-expanded circuit are the same object by construction. -/

namespace GPred
/-- Substitute parameters in a predicate. -/
def subst (σ : List (String × GExpr)) : GPred → GPred
  | .testBit c n => .testBit (c.subst σ) (n.subst σ)
  | .isZero e    => .isZero (e.subst σ)
  | .nonzero e   => .nonzero (e.subst σ)
end GPred

/-- Substitute parameters throughout a circuit. Loop binders SHADOW parameters (the binder is
    removed from `σ` inside the body), so substitution is capture-avoiding on binders. -/
def Circ.substE (σ : List (String × GExpr)) : Circ → Circ
  | .skip        => .skip
  | .X q         => .X (q.subst σ)
  | .CX a b      => .CX (a.subst σ) (b.subst σ)
  | .CCX a b c   => .CCX (a.subst σ) (b.subst σ) (c.subst σ)
  | .H q         => .H (q.subst σ)
  | .Rz q k      => .Rz (q.subst σ) (k.subst σ)
  | .measure q c => .measure (q.subst σ) (c.subst σ)
  | .cif c b     => .cif (c.subst σ) (b.substE σ)
  | .cifPar v n c q b =>
      .cifPar v (n.subst σ) (c.subst (σ.filter (fun p => p.1 != v)))
        (q.subst (σ.filter (fun p => p.1 != v))) (b.substE (σ.filter (fun p => p.1 != v)))
  | .prim n args => .prim n (args.map (fun e => e.subst σ))
  -- ⚠ THE MAP IS SUBSTITUTED TOO: a placement mentions the CALLER's parameters
  -- (`shift(m)`), so leaving it alone would freeze a stale `m` into the placed call.
  | .call n args m => .call n (args.map (fun e => e.subst σ)) (m.subst σ)
  | .ctrl c b    => .ctrl (c.subst σ) (b.substE σ)
  | .embed o b   => .embed (o.subst σ) (b.substE σ)
  | .ite p a b   => .ite (p.subst σ) (a.substE σ) (b.substE σ)
  | .seq a b     => .seq (a.substE σ) (b.substE σ)
  | .forRange v lo hi b =>
      .forRange v (lo.subst σ) (hi.subst σ) (b.substE (σ.filter (fun p => p.1 != v)))
  | .forRangeH v lo hi b =>
      .forRangeH v (lo.subst σ) (hi.subst σ) (b.substE (σ.filter (fun p => p.1 != v)))
  | .forRangeDown v hi b =>
      .forRangeDown v (hi.subst σ) (b.substE (σ.filter (fun p => p.1 != v)))

/-- **PLACE a circuit through a wire map** — the generalisation of `Circ.embed` from a contiguous
    offset to an arbitrary `MapExpr`, as a FUNCTION rather than a constructor.

    ⚠ THIS IS NOT `Circ.substE`.  `substE` is SLOT-BLIND: it rewrites every `GExpr` field of every
    node with the same substitution, so it would remap `Rz q k`'s ANGLE index and `forRange`'s
    BOUNDS as if they were wires.  `place` touches wire slots only — `Rz`'s `k` and every loop
    bound and predicate are left alone — which is possible because `Circ` keeps them in separate
    fields even though it does not distinguish them by type.

    ⚠ IT IS PARTIAL, AND THE TWO REFUSALS ARE THE HONEST ONES:
      * `prim n args` — a primitive's arguments mix wires with parameters exactly as a call's do,
        and `prim` has no placement field, so there is nothing to compose into.  Refused rather
        than remapped (which would corrupt the parameters) or ignored (which would drop the
        placement — the defect this whole field exists to remove).
      * a `table` map met by a non-closed wire expression — `MapExpr.apply`'s own refusal.
    A `call` is NOT a refusal any more: its placement field takes the composition.

    ⚠ `embed` IS CONSUMED, not preserved: `place m (embed o b)` is `place (m ∘ shift o) b`.  An
    `embed` under a map cannot be kept, because `m` acts on the outer wire space and `embed o` maps
    inner to outer — keeping both would need `m` to commute with the shift, which no map does in
    general. -/
def Circ.place : MapExpr → Circ → Option Circ
  | _, .skip        => some .skip
  | m, .X q         => (m.apply q).map Circ.X
  | m, .H q         => (m.apply q).map Circ.H
  | m, .CX a b      => match m.apply a, m.apply b with
                       | some a', some b' => some (.CX a' b')
                       | _,       _       => none
  | m, .CCX a b c   => match m.apply a, m.apply b, m.apply c with
                       | some a', some b', some c' => some (.CCX a' b' c')
                       | _,       _,       _       => none
  -- ⚠ `k` IS NOT A WIRE.  The rotation index is a parameter slot; mapping it is the
  -- `Rz 5 8`-instead-of-`Rz 5 3` corruption a slot-blind traversal produces.
  | m, .Rz q k      => (m.apply q).map (fun q' => .Rz q' k)
  -- ⚠⚠⚠ **A RECORD SLOT IS NOT A WIRE EITHER, AND MAPPING IT IS THE SAME CORRUPTION THE `Rz`
  -- ARM ABOVE REFUSES.  FIXED 2026-08-31; BOTH ARMS USED TO CARRY `m.apply c`.**
  --
  -- A placement addresses QUBITS.  The record namespace is GLOBAL, and a gadget's record base is
  -- SUPPLIED BY THE CALLER as an ordinary parameter (`Gidney2025.prog` §9.6), so it already
  -- arrives in the caller's absolute frame and must not be shifted again.
  --
  -- ★ THE CONSEQUENCE WAS LIVE, NOT HYPOTHETICAL.  `Gidney2025.prog:732` places
  --   `gidneyModAddBackRec(ell, modulus, …)` — which measures and reads `when c[…]` — under
  --   `@ shift(helpBase)`.  Its records landed at `helpBase + cb + …` while the unit's own `c:`
  --   band declares `cb + …`.
  --
  -- ★ AND IT MAKES THE FOUR RAILS AGREE.  `Circ.toBaseCom`, `Circ.runAt` and `Circ.denote` all
  --   leave the record unshifted (`EmbedIsAMap.lean`'s table); `Circ.place` was the only one that
  --   moved it, which is exactly why `embed o b ≡ place (shift o) b` needed a `RecordFree b` side
  --   condition.  ⚠ That file's §5 negative control is stated against the OLD arm and must be
  --   re-read as a record of the defect, not as a current fact.
  | m, .measure q c => (m.apply q).map (fun q' => .measure q' c)
  | m, .cif c b     => (Circ.place m b).map (fun b' => .cif c b')
  | m, .cifPar v n c q b => (Circ.place m b).map (Circ.cifPar v n c q)
  | m, .ctrl c b    => match m.apply c, Circ.place m b with
                       | some c', some b' => some (.ctrl c' b')
                       | _,       _       => none
  | _, .prim _ _    => none
  -- ★ THE POINT OF THE FIELD: an OPAQUE call is placed by COMPOSING maps.  No body is needed and
  -- nothing is dropped, which is what `Circ.embed` over a `call` could not do.
  | m, .call n args p => (m.comp p).map (fun p' => .call n args p')
  | m, .embed o b   => match m.comp (MapExpr.shift o) with
                       | some m' => Circ.place m' b
                       | none    => none
  | m, .ite p a b   => match Circ.place m a, Circ.place m b with
                       | some a', some b' => some (.ite p a' b')
                       | _,       _       => none
  | m, .seq a b     => match Circ.place m a, Circ.place m b with
                       | some a', some b' => some (.seq a' b')
                       | _,       _       => none
  -- ⚠ BOUNDS ARE NOT WIRES; only the body is placed.
  | m, .forRange v lo hi b  => (Circ.place m b).map (Circ.forRange v lo hi)
  | m, .forRangeH v lo hi b => (Circ.place m b).map (Circ.forRangeH v lo hi)
  | m, .forRangeDown v hi b => (Circ.place m b).map (Circ.forRangeDown v hi)

/-- A named gadget: formal parameters + body. -/
structure GadgetDef where
  name   : String
  params : List String
  body   : Circ
  /-- One-line description shown when the gadget library is printed. -/
  doc    : String := ""

/-- The gadget environment (the definitions a program may call). -/
abbrev GadgetEnv := List GadgetDef

/-- Look a gadget up by name. -/
def GadgetEnv.find (genv : GadgetEnv) (n : String) : Option GadgetDef :=
  genv.find? (fun d => d.name == n)

/-! ### §7c. ★★★ REVERSAL AS A GADGET NAME — the mechanism that lets `Circ.inv` be DELETED

⚠⚠ **THE ORDERING PROBLEM, AND WHY A CONSTRUCTOR WAS THE WRONG ANSWER TO IT.**
`Circ.reverse` cannot descend into an un-expanded `.call` — its `.call` arm returns the call
UNCHANGED — so reversing before inlining silently yields the FORWARD circuit.  `Circ.inv` existed
to defer reversal past inlining: keep a node, let `instantiate` inline first and reverse second.

That works, and it costs a constructor, 150 pattern arms across 97 files, and a permanent side
condition on every traversal.  It is also the wrong shape: **the reverse of a gadget is a GADGET**,
not a wrapper around a call to one.  Naming it says so, and makes the ordering true BY
CONSTRUCTION — the direction travels WITH the call and is resolved where the body arrives, so
there is no window in which a reversal can be applied to something that has not been inlined yet.

★ THE MARKER IS UNFORGEABLE.  `!` is not admitted in a surface identifier
(`FormalRV/QParamSpec/Parser.lean`'s atom rule takes alphanumerics and `_` only), so `!rev!g` cannot be
written in a `.prog` file and can only arise from `Circ.reverse`. -/

/-- The prefix marking a gadget name as "run this gadget backwards", as a `List Char`.

    ⚠⚠ **`List Char`, NOT `String.startsWith`, AND THAT IS LOAD-BEARING RATHER THAN STYLISTIC.**
    `String.startsWith` is the UTF-8 POSITIONAL API and DOES NOT REDUCE IN THE KERNEL — measured:
    neither `rfl` nor `decide` closes `"andChain".startsWith "!rev!" = false`.  Branching
    `Circ.instantiate` on it would leave the guard STUCK at every call, so every `rfl` about an
    elaborated program would break — far more than the direction hypothesis itself costs.
    `"abc".toList` DOES reduce and a structural `List Char` function reduces with it, so
    `isRev`/`dropRev` below close by `rfl` at any literal name.  (Same trap the repo already
    recorded for `String.splitOn`.) -/
def revMark : List Char := ['!', 'r', 'e', 'v', '!']

/-- The marker, as a `String`, for constructing names. -/
def revPrefix : String := String.ofList revMark

/-- Is this gadget name reversed?  KERNEL-REDUCIBLE — see `revMark`. -/
def isRev (n : String) : Bool := revMark.isPrefixOf n.toList

/-- Strip the marker.  KERNEL-REDUCIBLE. -/
def dropRev (n : String) : String := String.ofList (n.toList.drop revMark.length)

/-- Flip a gadget name's direction: `g ↔ !rev!g`.  An involution, which is what makes
    `reverse (reverse c) = c` on the call arm and is why a nested reversal needs no special
    case (the peel `Circ.reverse (.inv b) = b` that `revCostOk` had to refuse). -/
def flipRev (n : String) : String := if isRev n then dropRev n else revPrefix ++ n

/-- **A gadget call run BACKWARDS** — the replacement for the deleted `Circ.inv` node.  The
    direction rides on the NAME, so it survives `substE`, `place`, `peval` and fuel exhaustion:
    the four places an `inv` node could be separated from the body it was meant to reverse. -/
def Circ.callRev (n : String) (args : List GExpr) (m : MapExpr) : Circ :=
  .call (revPrefix ++ n) args m

/-- **STRUCTURAL REVERSE — AND THERE IS EXACTLY ONE OF THESE.**  `X`/`CX`/`CCX`/`H` are
    self-inverse; `seq` reverses; a loop runs its cells in the opposite order.

    ★★★ THE `.call` ARM FLIPS THE CALLEE'S DIRECTION, and that one arm is the whole of what used
    to be a SECOND function.  Until 2026-08-17 this file carried `Circ.reverse` (whose `.call` arm
    returned the call UNCHANGED — i.e. silently the FORWARD circuit) and `Circ.reverse` (which
    flipped it), identical on the other 16 arms.  Two functions differing only by a documented
    DEFECT is not a design, it is a second rail: every consumer had to know which one it had, and
    `lowerReadyUC` had grown one lemma for each.  The defective arm is deleted, not the function.

    ⚠ `Rz`, `measure` and `prim` are STILL returned unchanged, and that is still not their adjoint
    — `Rz q k` denotes `diag(1, e^{−iπ/2^k})` with a fixed sign.  `Circ.reverseOk` /
    `Circ.reverseOk` are the guards that say a term is genuinely reversible; they are NOT
    duplicates of each other (see their docstrings) and neither is merged here.

    The three loop forms mirror `toGate` exactly. An ASCENDING loop needs the index mirrored
    (`v ↦ lo+hi-1-v`); a `forRangeDown` does NOT — its reverse is literally
    `forRange v 0 hi b.reverse`, which is the payoff of keeping the descending constructor. -/
def Circ.reverse : Circ → Circ
  | .skip        => .skip
  | .X q         => .X q
  | .CX a b      => .CX a b
  | .CCX a b c   => .CCX a b c
  | .H q         => .H q
  | .Rz q k      => .Rz q k
  | .measure q c => .measure q c
  | .prim n args => .prim n args
  -- ★ THE ONE ARM THAT USED TO NEED A SECOND FUNCTION.
  | .call n args m => .call (flipRev n) args m
  | .cif c b     => .cif c b.reverse
  -- ★ the body reverses; the record order does not need to.  The per-record factors are all the
  --   SAME involution (the surface admits only a body that does not read `v`), so they commute,
  --   and mirroring the binder would only make the reversed body's cost depend on `v`.
  | .cifPar v n c q b => .cifPar v n c q b.reverse
  | .ctrl q b    => .ctrl q b.reverse
  | .embed o b   => .embed o b.reverse
  | .ite p a b   => .ite p a.reverse b.reverse
  | .seq a b     => .seq b.reverse a.reverse
  | .forRange v lo hi b =>
      .forRange v lo hi
        (b.reverse.substE
          [(v, GExpr.sub (GExpr.sub (GExpr.add lo hi) (GExpr.lit 1)) (GExpr.var v))])
  | .forRangeH v lo hi b =>
      -- reversing a HEAD-FIRST tree yields an ACCUMULATE tree
      .forRange v lo hi
        (b.reverse.substE
          [(v, GExpr.sub (GExpr.sub (GExpr.add lo hi) (GExpr.lit 1)) (GExpr.var v))])
  | .forRangeDown v hi b => .forRange v (.lit 0) hi b.reverse

/-! ### `Circ.parBody` survives the structural maps — it reads the HEAD only -/

theorem Circ.parBody_substE (b : Circ) (σ : List (String × GExpr)) :
    Circ.parBody (b.substE σ) = Circ.parBody b := by
  cases b with
  | ctrl q body => cases body <;> rfl
  | _ => rfl

theorem Circ.parBody_reverse (b : Circ) : Circ.parBody b.reverse = Circ.parBody b := by
  cases b with
  | ctrl q body => cases body <;> rfl
  | _ => rfl

/-- A placement keeps an admitted body admitted (it maps wires and keeps every head; the only head
    it changes is an `embed`, which is not an admitted body). -/
theorem Circ.parBody_place {m : MapExpr} {b b' : Circ} (hp : Circ.place m b = some b')
    (hb : Circ.parBody b = true) : Circ.parBody b' = true := by
  match b, hb with
  | .X q, _ =>
      simp only [Circ.place, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
  | .Rz q k, _ =>
      simp only [Circ.place, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
  | .CX a c, _ =>
      simp only [Circ.place] at hp
      split at hp
      · cases hp; rfl
      · cases hp
  | .ctrl a (.Rz t k), _ =>
      simp only [Circ.place] at hp
      split at hp
      · rename_i heq
        simp only [Option.map_eq_some_iff] at heq
        obtain ⟨_, _, rfl⟩ := heq
        cases hp; rfl
      · cases hp

/-- Inline every call ONE level, structurally. -/
def Circ.expand1 (genv : GadgetEnv) : Circ → Circ
  | .call n args m =>
      -- ★★ ONE-LEVEL expansion of a REVERSED call pushes the direction into the body with
      -- `Circ.reverse`, which flips any NESTED calls so the next step carries it on.  ⚠ This is NOT
      -- term-identical to full instantiation (see `Circ.instantiate`): reversing before unrolling
      -- puts the loop's `skip` seed at the other end.  `expand1` is a one-level view, not the
      -- elaboration path, so that is the right trade here.
      match genv.find (if isRev n then dropRev n else n) with
      | some d =>
          let body0 := d.body.substE (d.params.zip args)
          let body := if isRev n then body0.reverse else body0
          -- ★ THE PLACEMENT IS REALISED HERE, and ONLY here — inlining is what turns a map on a
          -- call into wire indices.  At the identity the body is returned untouched, so every
          -- program written before `place` existed expands to exactly the term it always did.
          if m.isId then body else (Circ.place m body).getD (.call (if isRev n then dropRev n else n) args m)
      | none   => .call n args m
  | .ctrl c b    => .ctrl c (b.expand1 genv)
  | .cif c b     => .cif c (b.expand1 genv)
  | .cifPar v n c q b => .cifPar v n c q (b.expand1 genv)
  | .embed o b   => .embed o (b.expand1 genv)
  | .ite p a b   => .ite p (a.expand1 genv) (b.expand1 genv)
  | .seq a b     => .seq (a.expand1 genv) (b.expand1 genv)
  | .forRange v lo hi b => .forRange v lo hi (b.expand1 genv)
  | .forRangeH v lo hi b => .forRangeH v lo hi (b.expand1 genv)
  | .forRangeDown v hi b => .forRangeDown v hi (b.expand1 genv)
  | c            => c

/-- Inline calls to depth `fuel`.

    ⚠ An earlier docstring said "the library is non-recursive; fuel bounds the nesting depth".
    That is FALSE: `unaryQROM` recurses on its address width. Since `expand1` does not fold `ite`,
    the recursive branch is re-expanded forever and `expand` simply runs out of fuel mid-recursion,
    leaving `call`s behind. Use `expandAt` when the program contains a recursive gadget. -/
def Circ.expand (genv : GadgetEnv) : Nat → Circ → Circ
  | 0,      c => c
  | fuel+1, c => Circ.expand genv fuel (c.expand1 genv)

/-- Does an un-inlined `call` remain?  (`Circ.noCall` is defined further down this file; the
    partial evaluator needs the test earlier, to stop at its fixpoint.) -/
def Circ.hasCall : Circ → Bool
  | .call _ _ _        => true
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.hasCall
  | .ite _ a b | .seq a b => a.hasCall || b.hasCall
  | .forRange _ _ _ b | .forRangeH _ _ _ b => b.hasCall
  | .forRangeDown _ _ b => b.hasCall
  | _                => false

/-- One step of PARTIAL EVALUATION: inline calls, and fold `ite` whose predicate is decidable
    from `known` — while leaving LOOPS INTACT.

    This is what parametric costing needs and `expand1` does not provide. A recursive gadget such
    as `unaryQROM` guards its recursion with `ite (nonzero d) …`; unless that guard is folded, the
    recursive branch expands forever. Folding it requires only that `d` be known — the LOOP BOUNDS
    may stay symbolic, which is exactly the split the papers use (small constant window widths,
    parametric iteration counts).

    A predicate is folded only when `GPred.freeVars` says every variable it reads is in `known`;
    otherwise both branches are kept. Loop binders are NOT added to `known`, so a guard depending
    on the loop index is correctly left symbolic for `CostExpr.iteE` to defer. -/
def Circ.peval1 (genv : GadgetEnv) (aenv : ArrEnv) (known : VarEnv) : Circ → Circ
  -- ★★ THE THIRD INLINER, AND IT MUST RESOLVE THE DIRECTION TOO.  ⚠ Unlike `instantiate` this is
  -- a ONE-LEVEL step under a fuel loop, so the body it substitutes may still contain calls and
  -- `Circ.reverse` (which cannot descend into one) would silently hand back the FORWARD circuit.
  -- `Circ.reverse` is the correct peel here: it flips any nested call's direction so the next step
  -- carries it on — the same trade `Circ.expand1` makes, for the same reason.
  | .call n args m =>
      match genv.find (if isRev n then dropRev n else n) with
      | some d =>
          -- ⚠ REVERSE FIRST, THEN PLACE — the order `Circ.expand1` uses, and the order this arm
          -- got WRONG until 2026-08-17.  Placing first meant that on a REFUSED placement the
          -- fallback `.call n args m` still carried `!rev!n`, and the reversal below then flipped
          -- it back to the FORWARD gadget: a silently un-reversed uncompute.  Reversing the
          -- substituted body first leaves nothing for the fallback to cancel.
          let body0 := d.body.substE (d.params.zip args)
          let body := if isRev n then body0.reverse else body0
          if m.isId then body else (Circ.place m body).getD (.call (if isRev n then dropRev n else n) args m)
      | none   => .call n args m
  | .ite p a b   =>
      if (p.freeVars (known.map (·.1))).isEmpty then
        (if p.eval known aenv then a.peval1 genv aenv known else b.peval1 genv aenv known)
      else .ite p (a.peval1 genv aenv known) (b.peval1 genv aenv known)
  | .ctrl c b    => .ctrl c (b.peval1 genv aenv known)
  | .cif c b     => .cif c (b.peval1 genv aenv known)
  | .cifPar v n c q b => .cifPar v n c q (b.peval1 genv aenv known)
  | .embed o b   => .embed o (b.peval1 genv aenv known)
  | .seq a b     => .seq (a.peval1 genv aenv known) (b.peval1 genv aenv known)
  | .forRange v lo hi b  => .forRange v lo hi (b.peval1 genv aenv known)
  | .forRangeH v lo hi b => .forRangeH v lo hi (b.peval1 genv aenv known)
  | .forRangeDown v hi b => .forRangeDown v hi (b.peval1 genv aenv known)
  | c            => c

/-- **Partial evaluation to a fixpoint (bounded by `fuel`).**  Inlines every call and folds every
    `known`-decidable `ite`, keeping loops symbolic. The result is what `costSymN` consumes to
    produce a PARAMETRIC resource expression.

    Stops as soon as the term is call-free rather than burning the remaining fuel: each pass walks
    the WHOLE tree, and the tree grows as gadgets inline, so surplus passes over an 11k-node result
    dominate the runtime. -/
def Circ.pevalAt (genv : GadgetEnv) (aenv : ArrEnv) (known : VarEnv) : Nat → Circ → Circ
  | 0,      c => c
  | fuel+1, c => if !c.hasCall then c else Circ.pevalAt genv aenv known fuel (c.peval1 genv aenv known)

/-- Render at GADGET level: calls print with their parameter names, e.g.
    `cAddModN(bits=bits, q=off+2, N=N, c=…, ctrl=…, flag=off+1)`. -/
def Circ.renderG (genv : GadgetEnv) (ind : String) : Circ → List String
  | .skip        => []
  | .X q         => [ind ++ "X(" ++ q.pretty ++ ")"]
  | .CX a b      => [ind ++ "CX(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
  | .CCX a b c   => [ind ++ "CCX(" ++ a.pretty ++ ", " ++ b.pretty ++ ", " ++ c.pretty ++ ")"]
  | .H q         => [ind ++ "H(" ++ q.pretty ++ ")"]
  -- ⚠ `k.prettyP true`, not `k.pretty`: a compound angle index printed bare gives `-π/2^i-t`,
  -- which reads as `(2^i)-t`.  Same ambiguity class as `GExpr.prettyP`'s right operand.
  | .Rz q k      => [ind ++ "Rz(" ++ q.pretty ++ ", -π/2^" ++ k.prettyP true ++ ")"]
  | .measure q c => [ind ++ "measure(" ++ q.pretty ++ ") → c[" ++ c.pretty ++ "]"]
  | .cif c b     => (ind ++ "if c[" ++ c.pretty ++ "]:") :: Circ.renderG genv (ind ++ "  ") b
  | .cifPar v n c q b =>
      (ind ++ "when ⊕ " ++ v ++ " < " ++ n.pretty ++ " . (c[" ++ c.pretty ++ "] ∧ " ++ q.pretty ++ "):")
        :: Circ.renderG genv (ind ++ "  ") b
  | .prim n args => [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"]
  | .call n args m =>
      let shown := match genv.find (if isRev n then dropRev n else n) with
        | some d => String.intercalate ", "
            ((d.params.zip args).map (fun pa => pa.1 ++ "=" ++ pa.2.pretty))
        | none   => String.intercalate ", " (args.map GExpr.pretty)
      [ind ++ n ++ "(" ++ shown ++ ")" ++ (if m.isId then "" else " @ (" ++ m.pretty ++ ")")]
  | .ctrl c b      => (ind ++ "controlled by qubit " ++ c.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") b
  | .embed o b     => (ind ++ "at offset " ++ o.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") b
  | .ite p a .skip => (ind ++ "if " ++ p.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") a
  | .ite p .skip b => (ind ++ "unless " ++ p.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") b
  | .ite p a b     => ((ind ++ "if " ++ p.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") a)
                        ++ ((ind ++ "else:") :: Circ.renderG genv (ind ++ "  ") b)
  | .seq a b       => Circ.renderG genv ind a ++ Circ.renderG genv ind b
  -- ⚠ `forH`, not `for`: `forRangeH` and `forRange` are DIFFERENT terms (head- vs tail-nested
  -- `seq`) and printed identically before 2026-08-14, so a printed circuit could not be read back.
  -- They are semantically equal (same unitary, same cost — proved in `FormalRV/QParamSpec/`), but a PRINTER
  -- must still distinguish them or the text is not a faithful record of the term.
  | .forRangeH v lo hi b =>
      (ind ++ "forH " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.renderG genv (ind ++ "  ") b
  | .forRangeDown v hi b =>
      (ind ++ "for " ++ v ++ " = " ++ hi.pretty ++ "-1 down to 0 do")
        :: Circ.renderG genv (ind ++ "  ") b
  | .forRange v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.renderG genv (ind ++ "  ") b

/-- Gadget-level rendering of a program. -/
def Circ.prettyG (genv : GadgetEnv) (c : Circ) : String :=
  String.intercalate "\n" (c.renderG genv "")

/-- True when no gadget call and no un-resolved `inv` remains — i.e. the program is fully
    expanded to primitives. `prim` is a NAMED unitary, not a call, so it does not block this
    (the guard that refuses `prim` is `basisDefined` / `cost?` / `toGate?`). -/
def Circ.noCall : Circ → Bool
  | .call _ _ _         => false
  | .ctrl _ b         => b.noCall
  | .cif _ b          => b.noCall
  | .cifPar _ _ _ _ b => b.noCall
  | .embed _ b        => b.noCall
  | .ite _ a b        => a.noCall && b.noCall
  | .seq a b          => a.noCall && b.noCall
  | .forRange _ _ _ b => b.noCall
  | .forRangeH _ _ _ b => b.noCall
  | .forRangeDown _ _ b => b.noCall
  | _                 => true

/-- Print the whole gadget library: each gadget's signature, doc, and body (bodies themselves
    render at gadget level, so the library reads as a layered set of definitions). -/
def GadgetEnv.pretty (genv : GadgetEnv) : String :=
  String.intercalate "\n\n" (genv.map (fun d =>
    "gadget " ++ d.name ++ "(" ++ String.intercalate ", " d.params ++ ")"
      ++ (if d.doc == "" then "" else "   -- " ++ d.doc) ++ "\n"
      ++ String.intercalate "\n" (Circ.renderG genv "  " d.body)))

/-! ## §5. Decidable guards — no silent defaults

Every partial entry point below is paired with a decidable guard, so a program that leaves an
entry point's domain is REFUSED rather than silently read as an identity or a zero cost.

**Argument convention.** Where both environments are fixed parameters they appear adjacent and
in the order `(env : VarEnv) (aenv : ArrEnv)`. `Circ.instantiate` is the one exception: its
`env` GROWS during the recursion, so it trails `fuel`, and the static configuration
(`genv`, `aenv`) leads. -/

/-- Fully inlined and lowerable to a `Gate`: no `call`, no `inv`, no `prim`, no quantum-only
    constructor. (`noCall` is the weaker "no `call`/`inv`" form.) -/
def Circ.basisDefined : Circ → Bool
  | .H _ | .call _ _ _ | .prim _ _ => false
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.basisDefined
  | .ite _ a b | .seq a b => a.basisDefined && b.basisDefined
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.basisDefined
  | _ => true

/-- No classical register is used: no `measure`, no `cif`. -/
def Circ.classicalFree : Circ → Bool
  | .measure _ _ | .cif _ _ | .cifPar _ _ _ _ _ => false
  | .ctrl _ b | .embed _ b => b.classicalFree
  | .ite _ a b | .seq a b => a.classicalFree && b.classicalFree
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.classicalFree
  | _ => true

/-- No quantum `ctrl` anywhere. -/
def Circ.ctrlFree : Circ → Bool
  | .ctrl _ _ => false
  | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => b.ctrlFree
  | .ite _ a b | .seq a b => a.ctrlFree && b.ctrlFree
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.ctrlFree
  | _ => true

/-- `Circ.reverse` really is the inverse here: no `measure` (irreversible), no `Rz` (needs the
    conjugate phase), no un-expanded `call` (`reverse` cannot descend into one), and no `prim`
    (the inverse of a named unitary is a DIFFERENT named unitary, not the same one). -/
def Circ.reverseOk : Circ → Bool
  | .measure _ _ | .Rz _ _ | .call _ _ _ | .prim _ _ => false
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.reverseOk
  | .ite _ a b | .seq a b => a.reverseOk && b.reverseOk
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.reverseOk
  | _ => true

/-- **`Circ.reverse` really is the inverse here** — the `Circ.reverse` counterpart of
    `Circ.reverseOk`, differing in exactly one arm and for exactly one reason.

    ★★ THESE TWO GUARDS ARE NOT A SECOND RAIL, AND THE DIFFERENCE IS NOT COSMETIC.  They answer
    DIFFERENT QUESTIONS, and the `.call` arm is where the questions diverge:

      `Circ.reverseOk`   — "is this term its own inverse AS IT STANDS, without inlining?"
                           REFUSES `.call`: nothing here knows what the callee is.
      `Circ.reverseDOk`  — "is this term reversible ONCE ITS CALLS ARE RESOLVED?"
                           ADMITS `.call`, because `Circ.reverse` flips the direction on the NAME
                           and the reversal survives to the inlining site.

    ⇒ `reverseDOk` is the right guard for an `uncompute` at the SURFACE (the checker can close over
    the callee transitively — `FormalRV/QParamSpec/Parser.lean`'s `reverseClosureOk`).  `reverseOk` is the
    right guard for a walk that must decide LOCALLY, and it is the CONSERVATIVE one: it refuses
    some terms it could now accept and nothing more.  Widening it would loosen a guard eleven
    consumer files rely on to exclude calls — the repo's permissive-constant vacuity shape.

    ⚠ `Rz` IS REFUSED BY BOTH, and no mechanism changes that: `Rz q k` denotes
    `diag(1, e^{−iπ/2^k})` with a fixed sign and its conjugate is not an `Rz`. -/
def Circ.reverseDOk : Circ → Bool
  | .measure _ _ | .Rz _ _ | .prim _ _ => false
  | .call _ _ _ => true
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.reverseDOk
  | .ite _ a b | .seq a b => a.reverseDOk && b.reverseDOk
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.reverseDOk
  | _ => true

/-- Free variables of a circuit. -/
def Circ.freeVars (bound : List String) : Circ → List String
  | .skip            => []
  | .X q | .H q      => q.freeVars bound
  | .CX a b | .Rz a b | .measure a b => a.freeVars bound ++ b.freeVars bound
  | .CCX a b c       => a.freeVars bound ++ b.freeVars bound ++ c.freeVars bound
  | .cif c b | .ctrl c b | .embed c b => c.freeVars bound ++ b.freeVars bound
  | .ite p a b       => p.freeVars bound ++ a.freeVars bound ++ b.freeVars bound
  | .seq a b         => a.freeVars bound ++ b.freeVars bound
  | .prim _ args     => (args.map (fun e => e.freeVars bound)).flatten
  -- ⚠ THE MAP IS PART OF THE TERM: its free variables are the call's free variables.
  | .call _ args m   => (args.map (fun e => e.freeVars bound)).flatten ++ m.freeVars bound
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      lo.freeVars bound ++ hi.freeVars bound ++ b.freeVars (v :: bound)
  | .forRangeDown v hi b => hi.freeVars bound ++ b.freeVars (v :: bound)
  | .cifPar v n c q b =>
      n.freeVars bound ++ c.freeVars (v :: bound) ++ q.freeVars (v :: bound) ++ b.freeVars (v :: bound)

/-- Array parameters a circuit references. -/
def Circ.arrSyms : Circ → List String
  | .skip            => []
  | .X q | .H q      => q.arrSyms
  | .CX a b | .Rz a b | .measure a b => a.arrSyms ++ b.arrSyms
  | .CCX a b c       => a.arrSyms ++ b.arrSyms ++ c.arrSyms
  | .cif c b | .ctrl c b | .embed c b => c.arrSyms ++ b.arrSyms
  | .ite p a b       => p.arrSyms ++ a.arrSyms ++ b.arrSyms
  | .seq a b         => a.arrSyms ++ b.arrSyms
  | .prim _ args     => (args.map GExpr.arrSyms).flatten
  | .call _ args m   => (args.map GExpr.arrSyms).flatten ++ m.arrSyms
  | .forRange _ lo hi b | .forRangeH _ lo hi b => lo.arrSyms ++ hi.arrSyms ++ b.arrSyms
  | .forRangeDown _ hi b => hi.arrSyms ++ b.arrSyms
  | .cifPar _ n c q b => n.arrSyms ++ c.arrSyms ++ q.arrSyms ++ b.arrSyms

/-! ### ★★★★★ GROUNDNESS — and why `hasCall = false` IS NOT IT

⚠⚠⚠ **`Circ.hasCall = false` IS AN INSUFFICIENT GROUNDNESS GUARD, AND THE TREE RELIED ON IT.**
Measured 2026-08-25 on `elabAt cxGadgets [] f [] (Circ.call "qclaCtrlInPlace" [4,2,0,1,5,1,9,14,18,22])`
(`CainXu2026.prog`), sweeping the fuel:

    fuel 21   hasCall = true    freeVars = ["r", "s"]
    fuel 22   hasCall = FALSE   freeVars = ["r"]      ← the window
    fuel 23   hasCall = FALSE   freeVars = ["r"]
    fuel 24   hasCall = FALSE   freeVars = ["r"]
    fuel 25+  hasCall = false   freeVars = []         ← actually ground

**THE TWO FLOORS ARE NOT THE SAME NUMBER — 22 versus 25 — so there is a three-fuel window in
which every `hasCall` guard in this tree passes on a term that is not ground.**  `hasCall` peels
`.call` nodes; it says nothing about a loop variable left behind by a partially-peeled
`forRange`, and neither `Circ.cost?` nor `Circ.wires` refuses one.

★ **WHAT A FREE VARIABLE COSTS, MEASURED — the two failure modes are different:**

  * IN A LOOP BOUND it silently prices as **ZERO TRIPS**.
    `forRange "i" 0 (var "nope") (X 0)` has `hasCall = false` and
    `cost? [] [] = some { cliff := 0 }`; supply `nope ↦ 7` and it is `{ cliff := 7 }`.
    A confident wrong number from a term that passes every `hasCall` guard.
  * IN A WIRE INDEX the cost is RIGHT and the WIRES are wrong: `X (var "nope")` costs
    `{ cliff := 1 }` (correct) but `wires [] [] = [0]` — the free name resolves to wire `0`.

⚠ **RETRACTION, so the window is not oversold.**  The `qclaCtrlInPlace` term above is the SECOND
mode, not the first: its `cost?` at fuel 22/23/24 is `{ t := 126, toff := 18, cliff := 25 }` —
**identical to fuel 48.**  That term's free `r` sits in a wire index, so its COST is not corrupted
and only a wire claim would be.  The cost-corruption witness is the synthetic loop-bound one
above, which is why both are shipped below.  A guard is still wrong to accept either.

★ **THE FIX IS `groundIn`, NOT `freeVars` ALONE.**  Demanding `freeVars [] = []` outright is TOO
STRONG: an unexpanded program legitimately carries its own PARAMETERS free (`shorProgram` mentions
`m`, `bits`, `N`, …), to be supplied by the `VarEnv` the cost walk is run under.  The honest
predicate is therefore *call-free, and every remaining free name is one the environment
supplies* — which is what `known` is. -/

/-- ★★★★★ **THE GROUNDNESS GUARD.**  Call-free AND carrying no free name outside `known`.

    `known` is the list of variables the ambient `VarEnv` supplies, so `groundIn [] c` is full
    groundness and `groundIn (env.map Prod.fst) c` is "ready to be priced under `env`".

    ⚠ THIS IS STRICTLY STRONGER THAN `hasCall = false` — see the fuel window above.  Anywhere a
    guard means *"the elaborate is finished"*, this is the predicate and `hasCall` is not. -/
def Circ.groundIn (known : List String) (c : Circ) : Bool :=
  !c.hasCall && (c.freeVars known).isEmpty

/-- Full groundness: no calls, no free names at all.  `groundIn []`.

    ⚠⚠⚠ **THE WORD "GROUND" IS TRIPLE-BOOKED IN THIS TREE, AND TWO OF THE THREE MEAN THE SAME
    THING WHILE THIS ONE DOES NOT.**  Read this before writing `ground` anywhere:

    | name | means | accepts `forRange 0 3 (X (var "i"))`? |
    |---|---|---|
    | `FormalRV.QParam.isGround` (`Elab.lean:457`) | `elabAt`'s image: every index a `.lit`, no `call`/`ite`/loop | **no** |
    | `ProgramAdapters.CircGround.ground` (`CircGround.lean:93`) | `instantiate`'s image — the SAME predicate, second copy | **no** |
    | `Circ.groundClosed` (here) | call-free ∧ no free names | **yes** |

    ⚠ THE FIRST TWO ARE A PRE-EXISTING DUPLICATE — the same predicate ARM FOR ARM (the arms are
    written in a different ORDER and with different binder names, so a textual diff does not show
    it; each also carries its own private `isLitE`).  Not deduplicated here — neither is mine and
    both have consumers — but recorded so the next reader does not make it three.

    ★ THIS ONE IS GENUINELY DIFFERENT and deliberately WEAKER: it accepts a loop whose bounds are
    closed, which is exactly the shape `elabAt`/`pevalAt` leave behind and exactly what `Circ.cost?`
    is built to price.  Demanding the other notion would refuse every term the cost walk exists for.
    So `isGround c = true → c.groundClosed = true`, and the converse is FALSE.
    ⚠ VERIFIED, NOT ASSERTED: on `forRange "i" 0 3 (X (var "i"))` — the positive control below —
    `(groundClosed, CircGround.ground) = (true, false)`. -/
def Circ.groundClosed (c : Circ) : Bool := c.groundIn []

theorem Circ.hasCall_false_of_groundIn {known : List String} {c : Circ}
    (h : c.groundIn known = true) : c.hasCall = false := by
  simp only [Circ.groundIn, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

theorem Circ.freeVars_isEmpty_of_groundIn {known : List String} {c : Circ}
    (h : c.groundIn known = true) : (c.freeVars known).isEmpty = true := by
  simp only [Circ.groundIn, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

/-- Every `call` in `c` names a gadget that EXISTS in `genv` and is applied to exactly as many
    arguments as it has parameters.

    ★ This exists because a real bug got through without it.  `Circ.substE` zips a gadget's
    parameter list against the argument list, and `List.zip` TRUNCATES: calling an 8-parameter
    gadget with 7 arguments silently shifts every argument after the missing one by a position
    (`ctrl` takes `tOff`'s value, `tOff` takes `cb`'s, and the last parameter falls through to the
    ambient environment).  In `GE2021Paper` §3 exactly that happened, and the guard still passed
    because `ctrl`, `tOff` and `cb` were all `0` in the test environment -- the misalignment was
    invisible precisely where it was being checked.

    An arity mismatch is never intentional, so this is a well-formedness check, not a lint. -/
def Circ.callsWellFormed (genv : GadgetEnv) : Circ → Bool
  -- ★ a REVERSED call is a call to the same gadget, so it is well-formed on the same terms.
  | .call n args _ => match genv.find (if isRev n then dropRev n else n) with
      | some d => d.params.length == args.length
      | none   => false
  | .prim _ _ => true
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.callsWellFormed genv
  | .ite _ a b | .seq a b => a.callsWellFormed genv && b.callsWellFormed genv
  | .forRange _ _ _ b | .forRangeH _ _ _ b => b.callsWellFormed genv
  | .forRangeDown _ _ b => b.callsWellFormed genv
  | _ => true

/-- The same check applied to every gadget body in an environment: an environment is well-formed
    when no gadget miscalls another.  Run this on a library once and every program built from it
    inherits the guarantee for its inlined bodies. -/
def GadgetEnv.wellFormed (genv : GadgetEnv) : Bool :=
  genv.all (fun d => d.body.callsWellFormed genv)

/-- The names of gadgets that `c` calls with the wrong number of arguments, or that do not exist,
    reported as `(name, given, expected)` -- `expected = none` means "no such gadget". -/
def Circ.badCalls (genv : GadgetEnv) : Circ → List (String × Nat × Option Nat)
  | .call n args _ => match genv.find (if isRev n then dropRev n else n) with
      | some d => if d.params.length == args.length then [] else [(n, args.length, some d.params.length)]
      | none   => [(n, args.length, none)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.badCalls genv
  | .ite _ a b | .seq a b => a.badCalls genv ++ b.badCalls genv
  | .forRange _ _ _ b | .forRangeH _ _ _ b => b.badCalls genv
  | .forRangeDown _ _ b => b.badCalls genv
  | _ => []

/-- Every bad call in an environment, tagged with the gadget whose body contains it. -/
def GadgetEnv.badCalls (genv : GadgetEnv) : List (String × String × Nat × Option Nat) :=
  genv.flatMap (fun d => (d.body.badCalls genv).map (fun b => (d.name, b.1, b.2.1, b.2.2)))

/-- Record slots a term WRITES.  A `measure q c` writes `c`; a loop body counts ONCE, because a
    slot indexed by the loop variable is one SITE, not one write per trip. -/
def Circ.recWrites : Circ → List GExpr
  | .measure _ c => [c]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.recWrites
  | .ite _ a b | .seq a b => a.recWrites ++ b.recWrites
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.recWrites
  | _ => []

/-- **IS EVERY `cif` READING A SLOT SOMETHING ALREADY WROTE?**  Walked in EXECUTION ORDER, carrying
    the slots written so far.  A loop body sees its own writes, because a later trip may legitimately
    read what an earlier trip stored. -/
def Circ.recReadOK : List GExpr → Circ → Bool
  -- ⚠ `.call` / `.prim` stay OPAQUE and therefore FALSE, exactly as the old `classicalOK` did.
  -- Returning `true` would make this vacuous on a program that is a sequence of calls — which
  -- `ge2021FullShor` is, so its guard would certify nothing.  Run it on the INSTANTIATED program.
  | _,  .call _ _ _ | _, .prim _ _ => false
  | _,  .measure _ _ => true
  | wr, .cif c b     => wr.contains c && Circ.recReadOK wr b
  | wr, .cifPar _ _ c _ b => wr.contains c && Circ.recReadOK wr b
  | wr, .ctrl _ b | wr, .embed _ b => Circ.recReadOK wr b
  | wr, .seq a b     => Circ.recReadOK wr a && Circ.recReadOK (wr ++ a.recWrites) b
  | wr, .ite _ a b   => Circ.recReadOK wr a && Circ.recReadOK wr b
  | wr, .forRange _ _ _ b | wr, .forRangeH _ _ _ b | wr, .forRangeDown _ _ b =>
      Circ.recReadOK (wr ++ b.recWrites) b
  | _,  _ => true

/-- ★★★ **THE CLASSICAL-REGISTER DISCIPLINE.**  Two clauses, and neither is the old one.

    THIS USED TO BE `| .measure q c => q == c` — "every measurement records into its own wire".
    That was not a discipline, it was an ALIAS, and it was forced: `Circ.toBaseCom` DISCARDED the
    record index (`| .measure q _ => Com.meas (off + q) …`) and `cif c` RE-MEASURED wire `c`, so an
    outcome survived only while it sat on the qubit it came from.  A record at a genuinely
    different address conditioned the reset on an unrelated wire — hence the alias.

    The lowering now HONOURS the second index (measure the qubit, flip the record wire), so a
    record is a real, separate location and the question changes from "is the record the qubit?"
    to the two things that can actually go wrong with a register that starts at 0 and has no
    clear instruction:

      WRITE-ONCE   a write is `rec := rec XOR outcome`, so ONE write assigns and TWO cancel;
      READ-AFTER-WRITE  records start at 0, so a `when` on an unwritten slot is a dead branch.

    ⚠ Both are properties the ALIAS could not even express — with `c = q` every read trivially
    "followed" its write, and a second measurement of the same qubit was invisible. -/
def Circ.classicalOK (c : Circ) : Bool :=
  c.recWrites.eraseDups.length == c.recWrites.length && Circ.recReadOK [] c

/-- **Every qubit wire a circuit TOUCHES**, as a list (duplicates kept; callers dedupe).

    Requires an INSTANTIATED circuit — indices are evaluated, so a `call` contributes nothing and
    is reported by `noCall` instead. This exists so CONNECTIVITY can be checked rather than
    assumed: a lookup that writes wires no adder ever reads is a circuit-shaped object, not a
    circuit, and nothing in the language noticed that until now. -/
def Circ.wires (env : VarEnv) (aenv : ArrEnv) : Circ → List Nat
  | .X q         => [q.eval env aenv]
  | .CX a b      => [a.eval env aenv, b.eval env aenv]
  | .CCX a b c   => [a.eval env aenv, b.eval env aenv, c.eval env aenv]
  | .H q         => [q.eval env aenv]
  | .Rz q _      => [q.eval env aenv]
  | .measure q c => [q.eval env aenv, c.eval env aenv]
  | .cif c b     => c.eval env aenv :: b.wires env aenv
  | .ctrl q b    => q.eval env aenv :: b.wires env aenv
  | .embed o b   => (b.wires env aenv).map (fun w => o.eval env aenv + w)
  | .ite p a b   => if p.eval env aenv then a.wires env aenv else b.wires env aenv
  | .seq a b     => a.wires env aenv ++ b.wires env aenv
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ b.wires ((v, lo.eval env aenv + k) :: env) aenv) []
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ b.wires ((v, k) :: env) aenv) []
  -- ★ the body counts once at the binder value `costN?` and `opSupports` charge it at (`v = 0`),
  --   selected record or not, and again at every selected record with that record's slot.
  | .cifPar v n c q b =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k => acc ++ (if q.eval ((v, k) :: env) aenv
            then c.eval ((v, k) :: env) aenv :: b.wires ((v, k) :: env) aenv else []))
        (b.wires ((v, 0) :: env) aenv)
  | _ => []

/-- The wires a circuit WRITES to (CX/CCX targets, X, and measured wires) — the subset that must
    be consumed downstream for the circuit to be connected. -/
def Circ.writeWires (env : VarEnv) (aenv : ArrEnv) : Circ → List Nat
  | .X q         => [q.eval env aenv]
  | .CX _ b      => [b.eval env aenv]
  | .CCX _ _ c   => [c.eval env aenv]
  | .measure q _ => [q.eval env aenv]
  | .cif _ b     => b.writeWires env aenv
  | .ctrl _ b    => b.writeWires env aenv
  | .embed o b   => (b.writeWires env aenv).map (fun w => o.eval env aenv + w)
  | .ite p a b   => if p.eval env aenv then a.writeWires env aenv else b.writeWires env aenv
  | .seq a b     => a.writeWires env aenv ++ b.writeWires env aenv
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ b.writeWires ((v, lo.eval env aenv + k) :: env) aenv) []
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ b.writeWires ((v, k) :: env) aenv) []
  | .cifPar v n _ q b =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k => acc ++ (if q.eval ((v, k) :: env) aenv
            then b.writeWires ((v, k) :: env) aenv else [])) []
  | _ => []

/-- `a` FEEDS `b` WITHIN `[lo, hi)`: every wire `a` writes inside that window is touched by `b`,
    and at least one is.

    The window matters. A lookup legitimately writes its own AND-ancillas, which it then cleans up
    itself; those are internal scratch, not outputs, and demanding the consumer touch them would
    make every correct circuit fail. So connectivity is asked ON THE CONSUMER'S FOOTPRINT: of the
    wires the producer writes there, all must be read. The non-emptiness clause is what stops the
    predicate from passing vacuously when the two sit on disjoint registers — which is exactly the
    failure mode it was written to catch. -/
def Circ.feedsWithin (env : VarEnv) (aenv : ArrEnv) (lo hi : Nat) (a b : Circ) : Bool :=
  let ws := (a.writeWires env aenv).filter (fun w => lo ≤ w && w < hi)
  !ws.isEmpty && ws.all (fun w => (b.wires env aenv).contains w)

/-- `a` FEEDS `b`: every wire `a` writes is touched by `b`. Strict form — use `feedsWithin` when
    `a` has internal scratch outside `b`'s footprint. -/
def Circ.feeds (env : VarEnv) (aenv : ArrEnv) (a b : Circ) : Bool :=
  (a.writeWires env aenv).all (fun w => (b.wires env aenv).contains w)

/-- The number of wires the circuit needs: one more than the largest index it touches.

    ⚠ Like `classicalOK`, this is BLIND TO `call` — `Circ.wires` has no arm for it, so an
    un-inlined gadget contributes nothing and the bound comes out far too small. `wellTypedWithin`
    below therefore REFUSES a circuit containing a call rather than reporting a bound for it. -/
def Circ.wireBound (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Nat :=
  (c.wires env aenv).foldl (fun a w => max a (w + 1)) 0

/-- **Well-typed within `n` wires**: the circuit is call-free and every index it touches is `< n`.
    This is the DSL-side mirror of the repo's `Gate.WellTyped n`, which is exactly the condition
    `n`-qubit denotation requires. -/
def Circ.wellTypedWithin (n : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Bool :=
  !c.hasCall && decide (c.wireBound env aenv ≤ n)

/-- Wires the circuit touches that lie OUTSIDE `[lo, hi)` — the witness list for a footprint
    violation, so a failing guard can say WHICH wire escaped rather than just that one did. -/
def Circ.wiresOutside (lo hi : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Circ) : List Nat :=
  (c.wires env aenv).filter (fun w => w < lo || hi ≤ w) |>.eraseDups

/-- Wires the circuit touches, deduplicated and sorted — the footprint.

    ⚠ THIS COUNTS CLASSICAL SLOTS AS WIRES.  `Circ.wires` returns BOTH indices of `.measure q c`
    and the condition index of `.cif c b` (`:711-712`), but `St` holds `q` and `c` in DISJOINT
    arrays (`:855-858`).  Over-approximating is the SAFE direction for a bound, which is why
    `wireBound`/`wellTypedWithin` are built on it — but it means a program that records to a high
    classical slot reports a footprint far above its true qubit count.  Use `qubitFootprint` when
    the question is "how many QUBITS", and `slotIndices` when it is "which classical slots". -/
def Circ.footprint (env : VarEnv) (aenv : ArrEnv) (c : Circ) : List Nat :=
  (c.wires env aenv).eraseDups.mergeSort (· ≤ ·)

/-- The QUBIT indices a circuit touches — `wires` minus the classical slots.  `.measure q c`
    contributes only `q`; `.cif c b` contributes only `b`'s qubits. -/
def Circ.qubitWires (env : VarEnv) (aenv : ArrEnv) : Circ → List Nat
  | .skip => []
  | .X q => [q.eval env aenv]
  | .H q => [q.eval env aenv]
  | .Rz q _ => [q.eval env aenv]
  | .CX a b => [a.eval env aenv, b.eval env aenv]
  | .CCX a b c => [a.eval env aenv, b.eval env aenv, c.eval env aenv]
  | .measure q _ => [q.eval env aenv]
  | .cif _ b => b.qubitWires env aenv
  | .seq a b => a.qubitWires env aenv ++ b.qubitWires env aenv
  | .ite _ a b => a.qubitWires env aenv ++ b.qubitWires env aenv
  | .ctrl q b => q.eval env aenv :: b.qubitWires env aenv
  | .embed off b => (b.qubitWires env aenv).map (fun w => off.eval env aenv + w)
  | .forRange x lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => b.qubitWires ((x, lo.eval env aenv + k) :: env) aenv)
  | .forRangeH x lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => b.qubitWires ((x, lo.eval env aenv + k) :: env) aenv)
  | .forRangeDown x hi b =>
      (List.range (hi.eval env aenv)).flatMap
        (fun k => b.qubitWires ((x, hi.eval env aenv - 1 - k) :: env) aenv)
  | .cifPar x n _ _ b =>
      (List.range (n.eval env aenv)).flatMap (fun k => b.qubitWires ((x, k) :: env) aenv)
  | .prim _ args => args.map (fun a => a.eval env aenv)
  | .call _ _ _ => []

/-- …deduplicated and sorted. -/
def Circ.qubitFootprint (env : VarEnv) (aenv : ArrEnv) (c : Circ) : List Nat :=
  (c.qubitWires env aenv).eraseDups.mergeSort (· ≤ ·)

/-- **Well-scoped**: every variable read is a declared parameter (or loop-bound), and every
    array parameter is supplied. A frozen program MUST satisfy this — otherwise a typo reads
    as qubit 0 and the digest faithfully records the typo. -/
def Circ.wellScoped (params : List String) (arrNames : List String) (c : Circ) : Bool :=
  (c.freeVars params).all (fun s => params.contains s) &&
  (c.arrSyms).all (fun s => arrNames.contains s)

/-- `Circ.applyNat`'s domain: the reversible fragment, with no classical register and no array
    parameters (`applyNat` evaluates index expressions at the EMPTY `ArrEnv`). -/
def Circ.applyNatDefined (c : Circ) : Bool :=
  c.basisDefined && c.classicalFree && c.arrSyms.isEmpty

/-! ## §7. Executable and proof-facing bit-value semantics

Two denotations over ONE syntax:

* `runAt`/`runOn` — EXECUTABLE, over `Array Bool` for the qubits and `Array Bool` for the
  classical bits. O(gates). Use this for every test.
* `denote` — PROOF-FACING, over `Nat → Bool` function pairs (qubits, classical bits).
  **Do not `#eval` it**: `seq` composes unshared closures, so evaluating an `n`-gate chain
  costs `2^n` (10 gates instant, 100 gates non-terminating — measured).

Both are BIT-VALUE semantics: they track computational-basis bits, not phases. `Rz` is
diagonal, so it is genuinely the identity on bit values. `H` is not diagonal and has no
bit-value meaning at all — `basisDefined` rejects it, and the guarded entry points refuse
rather than silently returning the input.

`Circ.applyNat` (§2 above) is the THIRD view of the same syntax, kept because the arithmetic
gadget proofs are stated on it; `applyNatDefined` is its guard. -/

/-- Machine state: qubit register and classical-bit register. -/
structure St where
  q : Array Bool := #[]
  c : Array Bool := #[]
deriving Repr

/-- Read a wire (out of range reads `false`). -/
def rd (s : Array Bool) (i : Nat) : Bool := s.getD i false

/-- Grow to at least `n` entries. -/
def growTo (s : Array Bool) (n : Nat) : Array Bool :=
  (List.range (n - s.size)).foldl (fun a _ => a.push false) s

/-- Write, growing the register if needed. -/
def wr (s : Array Bool) (i : Nat) (b : Bool) : Array Bool := (growTo s (i + 1)).set! i b

/-- **Executable bit-value semantics.** `off` accumulates `embed` shifts. -/
def Circ.runAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) : Circ → St → St
  | .skip,      s => s
  | .X q,       s => let i := off + q.eval env aenv; { s with q := wr s.q i (!(rd s.q i)) }
  | .CX a b,    s =>
      let ia := off + a.eval env aenv; let ib := off + b.eval env aenv
      { s with q := wr s.q ib (xor (rd s.q ib) (rd s.q ia)) }
  | .CCX a b c, s =>
      let ia := off + a.eval env aenv; let ib := off + b.eval env aenv
      let ic := off + c.eval env aenv
      { s with q := wr s.q ic (xor (rd s.q ic) (rd s.q ia && rd s.q ib)) }
  | .H _,       s => s          -- no bit-value meaning; guarded by `basisDefined`
  | .Rz _ _,    s => s          -- diagonal: genuinely identity on bit values
  | .measure q c, s =>
      let iq := off + q.eval env aenv
      { s with c := wr s.c (c.eval env aenv) (rd s.q iq) }
  | .cif c b,   s => if rd s.c (c.eval env aenv) then b.runAt env aenv off s else s
  | .cifPar v n c q b, s =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k =>
          if q.eval ((v, k) :: env) aenv then
            (if rd acc.c (c.eval ((v, k) :: env) aenv) then b.runAt ((v, k) :: env) aenv off acc else acc)
          else acc) s
  | .ctrl q b,  s => if rd s.q (off + q.eval env aenv) then b.runAt env aenv off s else s
  | .embed o b, s => b.runAt env aenv (off + o.eval env aenv) s
  | .ite p a b, s => if p.eval env aenv then a.runAt env aenv off s else b.runAt env aenv off s
  | .seq a b,   s => b.runAt env aenv off (a.runAt env aenv off s)
  | .forRange v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.runAt ((v, lo.eval env aenv + k) :: env) aenv off acc) s
  | .forRangeH v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.runAt ((v, lo.eval env aenv + k) :: env) aenv off acc) s
  | .forRangeDown v hi b, s =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => b.runAt ((v, k) :: env) aenv off acc) s
  | .prim _ _,  s => s          -- named unitary: no bit-value meaning (`basisDefined` refuses)
  | .call _ _ _,  s => s          -- a call has no meaning until inlined

/-- Run on an `nq`-wire register loaded from bit-pattern `x`; returns the qubit wires. -/
def Circ.runOn (env : VarEnv) (aenv : ArrEnv) (nq x : Nat) (c : Circ) : List Bool :=
  let s0 : St := { q := (List.range nq).foldl (fun a i => a.push (Nat.testBit x i)) #[], c := #[] }
  let s1 := c.runAt env aenv 0 s0
  (List.range nq).map (fun i => rd s1.q i)

/-- **Run, returning the CLASSICAL register too.**  `runOn` reports only the qubit array, so a
    measurement outcome — which `Circ.mz` writes to `s.c` and then CLEARS from the wire — is
    invisible to it.  Any check about what a readout MEASURED needs this variant. -/
def Circ.runOnC (env : VarEnv) (aenv : ArrEnv) (nq nc x : Nat) (c : Circ) :
    List Bool × List Bool :=
  let s0 : St := { q := (List.range nq).foldl (fun a i => a.push (Nat.testBit x i)) #[], c := #[] }
  let s1 := c.runAt env aenv 0 s0
  ( (List.range nq).map (fun i => rd s1.q i)
  , (List.range nc).map (fun i => rd s1.c i) )

/-- Guarded run: `none` exactly when the circuit has no bit-value meaning. -/
def Circ.runOn? (env : VarEnv) (aenv : ArrEnv) (nq x : Nat) (c : Circ) : Option (List Bool) :=
  if c.basisDefined then some (c.runOn env aenv nq x) else none

/-- **Proof-facing bit-value semantics** over function-pair states `(qubits, classical bits)`.
    Do NOT `#eval` (see §7). -/
def Circ.denote (env : VarEnv) (aenv : ArrEnv) :
    Circ → (Nat → Bool) × (Nat → Bool) → (Nat → Bool) × (Nat → Bool)
  | .skip,      s => s
  | .X q,       s => let i := q.eval env aenv
                     (fun j => if j = i then !(s.1 i) else s.1 j, s.2)
  | .CX a b,    s => let ia := a.eval env aenv; let ib := b.eval env aenv
                     (fun j => if j = ib then xor (s.1 ib) (s.1 ia) else s.1 j, s.2)
  | .CCX a b c, s => let ia := a.eval env aenv; let ib := b.eval env aenv
                     let ic := c.eval env aenv
                     (fun j => if j = ic then xor (s.1 ic) (s.1 ia && s.1 ib) else s.1 j, s.2)
  | .H _,       s => s
  | .Rz _ _,    s => s
  | .measure q c, s => let iq := q.eval env aenv; let ic := c.eval env aenv
                       (s.1, fun j => if j = ic then s.1 iq else s.2 j)
  | .cif c b,   s => if s.2 (c.eval env aenv) then b.denote env aenv s else s
  | .cifPar v n c q b, s =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k =>
          if q.eval ((v, k) :: env) aenv then
            (if acc.2 (c.eval ((v, k) :: env) aenv) then b.denote ((v, k) :: env) aenv acc else acc)
          else acc) s
  | .ctrl q b,  s => if s.1 (q.eval env aenv) then b.denote env aenv s else s
  | .embed o b, s =>
      let d := o.eval env aenv
      let inner := b.denote env aenv (fun j => s.1 (j + d), s.2)
      (fun i => if d ≤ i then inner.1 (i - d) else s.1 i, inner.2)
  | .ite p a b, s => if p.eval env aenv then a.denote env aenv s else b.denote env aenv s
  | .seq a b,   s => b.denote env aenv (a.denote env aenv s)
  | .forRange v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.denote ((v, lo.eval env aenv + k) :: env) aenv acc) s
  | .forRangeH v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.denote ((v, lo.eval env aenv + k) :: env) aenv acc) s
  | .forRangeDown v hi b, s =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => b.denote ((v, k) :: env) aenv acc) s
  | .prim _ _,  s => s
  | .call _ _ _,  s => s

/-! ⚠ LANE REAP 2026-08-13 — `Circ.denote?` DELETED (was here).  It read

      def Circ.denote? env aenv c s := if c.basisDefined then some (c.denote env aenv s) else none

and advertised itself as "the entry point a proof should use".  Nothing used it: measured
0 occurrences of the token `denote?` anywhere in the repo outside its own definition and two
docstrings, against 613 bare `.denote` call sites.  Worse, the guard did not guard what it
claimed — `basisDefined` ACCEPTS `Rz` (see `basisDefined`, §7 above), so `denote?` returned
`some` on rotation-carrying circuits whose `denote` erases the rotation.  A guard that admits
the erased constructor is not a guard; it is a false receipt.  ★ If you need a guarded
denotation, FIX `basisDefined` first and put the guard at the call site — do not re-add a
second `denote`-shaped function.  Original in `.autoresearch/ge2021/salvage/lane-reap/`. -/

/-! ## §8. Sound lowering into the repo's `Gate` IR -/

/-- Adding one control raises `X → CX → CCX`; a `CCX` would need a 3-control gate, which
    `Gate` does not have, so the lowering FAILS rather than dropping the control. -/
def Gate.ctrlBy (c : Nat) : FormalRV.Framework.Gate → Option FormalRV.Framework.Gate
  | .I         => some .I
  | .X q       => some (.CX c q)
  | .CX a b    => some (.CCX c a b)
  | .CCX _ _ _ => none
  | .seq g h   =>
      match Gate.ctrlBy c g, Gate.ctrlBy c h with
      | some g', some h' => some (.seq g' h')
      | _, _ => none

/-- **Lowering to the repo's `Gate`**; `none` exactly when the program leaves the reversible
    fragment (`H`, `Rz`, `measure`, `cif`, `prim`, an un-expanded `call`, an `inv` that
    `instantiate` has not yet resolved, or an unlowerable control).

    The three loop forms build exactly the three `Gate.seq` association shapes `Circ.toGate`
    builds: `forRange` accumulates left, `forRangeH` nests head-first, `forRangeDown`
    accumulates left over the reversed range. -/
def Circ.toGate? (env : VarEnv) (aenv : ArrEnv) : Circ → Option FormalRV.Framework.Gate
  | .skip        => some .I
  | .X q         => some (.X (q.eval env aenv))
  | .CX a b      => some (.CX (a.eval env aenv) (b.eval env aenv))
  | .CCX a b c   => some (.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv))
  | .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .call _ _ _ | .prim _ _ | .cifPar _ _ _ _ _ => none
  | .ctrl c b    =>
      match b.toGate? env aenv with
      | some g => Gate.ctrlBy (c.eval env aenv) g
      | none   => none
  | .embed o b   =>
      match b.toGate? env aenv with
      | some g => some (gateShift (o.eval env aenv) g)
      | none   => none
  | .ite p a b   => if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv
  | .seq a b     =>
      match a.toGate? env aenv, b.toGate? env aenv with
      | some g, some h => some (.seq g h)
      | _, _ => none
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv with
          | some g, some h => some (FormalRV.Framework.Gate.seq g h)
          | _, _ => none)
        (some .I)
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match b.toGate? ((v, lo.eval env aenv + k) :: env) aenv, acc with
          | some g, some h => some (FormalRV.Framework.Gate.seq g h)
          | _, _ => none)
        (some .I)
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, b.toGate? ((v, k) :: env) aenv with
          | some g, some h => some (FormalRV.Framework.Gate.seq g h)
          | _, _ => none)
        (some .I)

-- ⚠ DELETED 2026-08-13 — `Circ.toGate! (env) (aenv) (c) := (c.toGate? env aenv).getD .I`.
-- A `.getD .I` wrapper is a SILENT-IDENTITY rail: every program `toGate?` refuses (every `H`,
-- `Rz`, `measure`, `cif`, `prim`, un-expanded `call`, unresolved `inv`, unlowerable control)
-- came back as `Gate.I`, so a theorem stated on it could not tell "lowers to the identity" from
-- "does not lower". It had ZERO consumers repo-wide (census 2026-08-13: one hit, its own
-- definition), and was on the one-semantics allowlist as LEGACY. Use `Circ.toGate?` and match
-- on the `Option`; that is the CANONICAL-HELPER `Circ.toBaseCom` itself calls.

/-! ## §9. Resource cost, tallied over the program's own AST -/

/-- Cost by gate class. -/
structure Cost where
  t     : Nat := 0   -- T gates (7 per Toffoli, the repo's convention)
  /-- TOFFOLI gates specifically.  `t` alone cannot serve: with `Rz` costed by index a `T` gate
      contributes `t = 1` without being a Toffoli, so `t / 7` is not the Toffoli count in any
      program containing rotations — and the semi-classical QFT is nothing but rotations.  The
      papers' headline metric is Toffolis, so it needs its own field. -/
  toff  : Nat := 0
  cliff : Nat := 0   -- X / CX / H
  rot   : Nat := 0   -- Rz
  meas  : Nat := 0   -- measure
deriving Repr, DecidableEq

/-- Add two cost vectors. -/
def Cost.add (a b : Cost) : Cost :=
  { t := a.t + b.t, toff := a.toff + b.toff, cliff := a.cliff + b.cliff
  , rot := a.rot + b.rot, meas := a.meas + b.meas }

instance : Add Cost := ⟨Cost.add⟩

/-- Two cost vectors agreeing field by field are equal. -/
theorem cost_ext {a b : Cost} (ht : a.t = b.t) (hto : a.toff = b.toff)
    (hc : a.cliff = b.cliff) (hr : a.rot = b.rot) (hm : a.meas = b.meas) : a = b := by
  cases a; cases b; simp_all

/-- The empty cost is a left unit of `+`. -/
theorem cost_zero_add (a : Cost) : ({} : Cost) + a = a := by
  cases a
  show Cost.add _ _ = _
  simp only [Cost.add, Cost.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### §9a. ★★★ PRICING WHAT THE LOWERING ACTUALLY EMITS (2026-08-20)

⚠⚠ **THE DEFECT THIS SECTION FIXES.**  `xCtrlCost`'s docstring used to read *"Exactly
`Gate.ctrlBy`'s domain: `Gate` has `X`, `CX` and `CCX` and no ancilla, so three or more controls
is not expressible"*.  **That stopped being true on 2026-08-13.**  `Circ.toBaseCom`'s `.ctrl` arm
no longer routes the body through `Circ.toGate?`/`Gate.ctrlBy`; it lowers the body to a `BaseCom`
and calls `Com.control?` (`Core/ControlCompile.lean` §4), which controls **each `embedU` leaf**
with `BaseUCom.control` (`Core/UnitaryOps.lean:991`).  `{R, CNOT}` **is** closed under one
control, so there is no depth limit at all — the compiler ACCEPTS `ctrl c (CCX x y z)` while the
cost walk REFUSED it.  `toGate?` survives only on the PPM / contract-IR rail, which is why
`FormalRV/QParamSpec/FormalRV.Examples.Shor.R.lean` §2.1 can exhibit, on one term and ∀ wires ∀ dim,
`toGate? = none` (DEAD rail) beside `toBaseCom = isSome` (LIVE rail).

**WHAT `BaseUCom.control` EMITS, per leaf** (this is the whole cost model):

| leaf | image under one control | leaf census of the image |
|---|---|---|
| `app1 (R θ φ λ) t` | `controlled_R q t θ φ λ` (`UnitaryOps.lean:968`) | **4 `app1` + 2 `app2`** |
| `app2 CNOT m n`    | `CCX q m n` (`QuantumGate.lean:189`)            | **9 `app1` + 6 `app2`** |
| `app3 _ _ _ _`     | vacuous — `BaseUnitary 3` is uninhabited        | — |

So one control is the linear map `(a₁, a₂) ↦ (4a₁ + 9a₂, 2a₁ + 6a₂)` on the leaf census, i.e.
`M = [[4,9],[2,6]]`, eigenvalues `5 ± √19` — **≈ 9.36× per control**.  `cskip ↦ cskip` costs
nothing and `meas ↦ none` is refused, which is why the two `none`s that remain are real.

⚠⚠ **DO NOT PRICE `Descent/CtrlElim.lean`.**  `Circ.ctrlOne` / `R_CtrlCCX` decompose a controlled
Toffoli into **3** Toffolis with a **borrowed ancilla**.  `toBaseCom` never calls them.  Costing
one decomposition while lowering through another puts a NUMBER on one circuit and a MEANING on
another — the two-rail failure re-created inside the cost model.

⚠ **THE TARGET IS AN INCLUSION, NOT AN EQUALITY**, and it cannot be made an equality:
`Com.control?` additionally refuses when the control wire lies in a leaf's `support`, and
`Circ.costSymN` takes no `VarEnv`/`ArrEnv` so it cannot evaluate a wire to test that.  The
freshness side condition is a `W`-level obligation and stays there.  What IS closed is
`FormalRV.QParamSpec.Norm.cost_is_total_on_lowerable`: **if the program lowers, the cost is defined.** -/

/-- **The blocks the control compiler emits**, as a pair `(r, x)`: `r` `controlled_R` blocks and
    `x` `CCX` trees.  `ctrlBlocks k p` applies `k` further controls to a term whose current block
    census is `p`.

    One control expands each block into its leaves — `controlled_R` is `4 app1 + 2 app2`, a `CCX`
    tree is `9 app1 + 6 app2` — and then sends each `app1` leaf to a `controlled_R` block and each
    `app2` leaf to a `CCX` tree.  Both steps compose to the single matrix
    `(r, x) ↦ (4r + 9x, 2r + 6x)`. -/
def ctrlBlocks : Nat → Nat × Nat → Nat × Nat
  | 0,     p      => p
  | k + 1, (r, x) => ctrlBlocks k (4 * r + 9 * x, 2 * r + 6 * x)

/-- **The price of a block census.**  A `CCX` tree is the repo's Toffoli — `{ t := 7, toff := 1 }`,
    its 2 `H` and 6 `CNOT` frame folded into that convention exactly as `xCtrlCost 2` always did.
    A `controlled_R` block is charged its literal leaf census: 4 single-qubit rotations + 2 CNOTs.

    ⚠ **THE DECLARED APPROXIMATION.**  `controlled_R`'s four `app1`s are `Rz((φ+λ)/2)`,
    `Rz((λ−φ)/2)`, `R(−θ/2, 0, −(φ+λ)/2)` and `R(θ/2, φ, 0)`.  When the source leaf is a `Z`-type
    rotation (`θ = 0`, which is every `Rz`, `T`, `T†`, `S`) the fourth is `R 0 0 0 = I` and the
    other three are genuine `Rz`s; when it is an `H` or an `X` (`θ ≠ 0`) two of them are **not**
    `Z`-rotations at all, so `rzCost` — whose entire domain is the angle `−π/2^k` — has nothing to
    say about them and no index-faithful price exists inside `Nat → Option Cost`.  We therefore
    charge every `controlled_R` block uniformly as `rot := 4, cliff := 2`.  This OVER-charges `rot`
    and UNDER-charges `cliff` on the special-angle leaves (`H`, `X`, `S`), and is exact on none of
    them.  It is a convention, declared here, not a measurement. -/
def blocksCost : Nat × Nat → Cost
  | (r, x) => { t := 7 * x, toff := x, cliff := 2 * r, rot := 4 * r }

/-- **An `X` under `n` quantum controls — the price of what `Com.control?` emits.**

    `costN?` reaches this from three call sites via an offset (`.X ↦ n`, `.CX ↦ n+1`,
    `.CCX ↦ n+2`), which ASSERTS that the three lineages coincide as circuits.  Two of them
    genuinely do: `control q (CNOT m n) = CCX q m n` **definitionally**, so a `.CX` under `n−1`
    controls and a `.CCX` under `n−2` controls are the *same term*, and the recursion below is
    exact for both at every `n`.

    ⚠⚠ **NAMED, DATED DEFECT — `xCtrlCost-undercounts-the-X-lineage`, 2026-08-20.**  The `.X`
    lineage does NOT coincide.  `.X` lowers to a single `app1` leaf, so under `n` controls it emits
    `ctrlBlocks (n−1) (1, 0)` blocks, not `ctrlBlocks (n−2) (0, 1)`: at `n = 3` the real emission is
    `(316, 188)` leaves against the `(90, 54)` charged here — a **≈3.5× UNDERCOUNT, the bad
    direction.**  This is PRE-EXISTING: the single number already diverged at `n = 1` (`{cliff := 1}`
    charged for a `controlled_R` block that is really `{cliff := 2, rot := 4}`) and at `n = 2`.
    Making it lineage-exact would MOVE `xCtrlCost 1` and `xCtrlCost 2`, which is forbidden — every
    existing cost theorem in the tree is pinned to those two values.  Recorded, not fixed.
    Fixing it means splitting the three call sites into three functions, and that is its own task.

    ★ `xCtrlCost 2` is the `k = 0` instance of the recursion, not a special case — the new formula
    REPRODUCES the frozen value rather than replacing it (`xCtrlCost_two`, below, is `rfl`).
    `xCtrlCost` is now TOTAL; the `Option` is kept so no signature moves. -/
def xCtrlCost : Nat → Option Cost
  | 0     => some { cliff := 1 }                       -- X
  | 1     => some { cliff := 1 }                       -- CX
  | n + 2 => some (blocksCost (ctrlBlocks n (0, 1)))   -- CCX tree under `n` further controls

/-- **An `H` under `n` quantum controls.**  `.H q` lowers to ONE `app1` leaf
    (`GateLangLower.lean:76`), so `n ≥ 1` controls emit `ctrlBlocks (n−1) (1, 0)` blocks.
    `n = 0` is the frozen `{ cliff := 1 }`.

    This arm used to be `none` for every `n ≥ 1`, and `ctrl 0 (H 1)` was the shipped witness of
    `FormalRV.QParamSpec.Norm.cost_is_not_total_on_lowerable` — a term `toBaseCom` accepts and the cost
    walk refused. -/
def hCtrlCost : Nat → Option Cost
  | 0     => some { cliff := 1 }                       -- H
  | n + 1 => some (blocksCost (ctrlBlocks n (1, 0)))   -- controlled_R block under `n` further ctls

/-- **An `Rz q k`** — phase `-π/2^k` on `|1⟩` — costed BY ITS INDEX.

    `k = 0` is `Z` and `k = 1` is `S`: both Clifford, neither a rotation. `k = 2` is `T`: one T
    gate. Only `k ≥ 3` needs synthesis and is a genuine `rot`. Discarding `k` — which `cost?` did
    until now — files every `Z`, every `S` and every `T` under `rot`, so in a program containing
    rotations neither `t` nor `cliff` means anything. -/
def rzCost (k : Nat) : Cost :=
  match k with
  | 0 => { cliff := 1 }        -- Z
  | 1 => { cliff := 1 }        -- S
  | 2 => { t := 1 }            -- T
  | _ => { rot := 1 }          -- needs synthesis

/-- **A singly-controlled `Rz q k`.**  `CZ` (`k = 0`) is `H · CX · H`. Otherwise the standard
    identity `CRz(θ) = Rz(θ/2) · CX · Rz(-θ/2) · CX`, whose two rotations sit at index `k+1`. -/
def crzCost (k : Nat) : Cost :=
  if k = 0 then { cliff := 3 } else rzCost (k + 1) + rzCost (k + 1) + { cliff := 2 }

/-- Index `1`: two `T` gates and two Cliffords. -/
theorem crzCost_one : crzCost 1 = { t := 2, cliff := 2 } := rfl

/-- **An `Rz` under `n ≥ 2` quantum controls**; the argument is `n − 2`.

    The INNERMOST control does not go through `Com.control?` at all: `.ctrl q (.Rz t k)` has its
    own lowering arm (`GateLangLower.lean:133`), a single `embedU` holding the 5-leaf term
    `Rz(λ/2) cq ⨾ CNOT ⨾ Rz(−λ/2) ct ⨾ CNOT ⨾ Rz(λ/2) ct` — **3 `app1` + 2 `app2`**.  The remaining
    `n − 1` controls are per-leaf, so the block census is `ctrlBlocks (n−2) (3, 2)`.

    ★ **It does not read `k`,** and it cannot: past the first control the rotation indices are the
    halved angles of the ABC blocks, which `rzCost` cannot classify (see `blocksCost`).  That the
    price is a constant in `n` is what lets `costSymN` charge it as a `CostExpr.lit` — no new
    `CostExpr` constructor, hence no spec-syntax change.

    ⚠ **SEPARATE PRE-EXISTING DEFECT, `crzCost-undercounts-by-one-rotation`, 2026-08-20, NOT FIXED
    HERE.**  The `n = 1` arm above (`crzCost`) charges `rzCost (k+1) + rzCost (k+1) + {cliff := 2}`
    — **two** rotations — for a term that emits **three** (`Rz(λ/2)` twice on the target and once
    on the control).  At `k = 0` the emission is 3 index-1 (S-class) + 2 CNOT = `{cliff := 5}`
    while `crzCost 0 = { cliff := 3 }`.  Fixing it MOVES published numbers — every `Circ.CZ`, every
    `cphase`, every QFT ladder in GE2021/Gidney/Shor — so it is filed, not repaired, by a task
    whose invariant is that no currently-`some` value moves. -/
def rzCtrlCost (k : Nat) : Cost := blocksCost (ctrlBlocks k (3, 2))

/-! ### §8b. LOOP BINDERS AND REVERSAL-SAFETY — the canonical copies

⚠⚠ **BOTH OF THESE WERE DEFINED DOWNSTREAM, IN DUPLICATE, AND `Circ.costN?` COULD NOT SEE EITHER.**
`loopBinders` existed character-for-character twice (`FormalRV/Descent/CallInv.lean` and
`FormalRV/QParam/EmbedIsAMap.lean`); `revCostOk` existed once, in `FormalRV/QParam/ExF_CallInvPrim.lean`,
under a note saying the canonical copy "now lives in `GateLang.lean` §8b" — which it did not, so
`FormalRV/QParam/ExC_MeasCif.lean` consumed a `Circ.revCostOk` that was never declared and was RED.
Landed here, once, 2026-08-17. -/

/-- Every loop binder a term introduces. -/
def Circ.loopBinders : Circ → List String
  | .cif _ b | .ctrl _ b | .embed _ b => Circ.loopBinders b
  | .ite _ a b | .seq a b => Circ.loopBinders a ++ Circ.loopBinders b
  | .forRange v _ _ b | .forRangeH v _ _ b => v :: Circ.loopBinders b
  | .forRangeDown v _ b => v :: Circ.loopBinders b
  | .cifPar v _ _ _ b => v :: Circ.loopBinders b
  | _ => []

/-- ★★★ **WHEN `.inv b` COSTS EXACTLY WHAT `b` COSTS.**

    `Circ.reverse` is cost-preserving except on three shapes, and this is the decision procedure
    for "none of them occurs":

    * a NESTED `.inv` — `Circ.reverse (.inv b) = b` PEELS the node, so the two sides differ;
    * an ASCENDING loop whose bounds READ ITS OWN BINDER, or whose bounds mention a name the body
      rebinds.  `Circ.reverse` mirrors the trip index by substituting `v ↦ (lo + hi) - 1 - v`, and
      that expression is evaluated INSIDE the loop, where an inner loop may have rebound one of
      `lo`/`hi`'s variables.

    ⚠ `forRangeDown` needs NEITHER loop condition — its reverse carries no substitution at all,
    which is the payoff of keeping the descending constructor.

    ⚠ THIS IS NOT `Circ.reverseOk` (§8 above).  That one asks whether a term is REVERSIBLE AT ALL
    (it refuses `measure`, `Rz`, `call`, `prim`); this one asks whether reversal preserves the COST
    TALLY, which is a weaker and different question — `Rz` reverses to a different angle but the
    same `rot` count. -/
def Circ.revCostOk : Circ → Bool
  | .cif _ b | .ctrl _ b | .embed _ b => Circ.revCostOk b
  | .ite _ a b | .seq a b => Circ.revCostOk a && Circ.revCostOk b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (lo.freeVars [] ++ hi.freeVars []).all (fun s => !((Circ.loopBinders b).contains s))
        && !((lo.freeVars [] ++ hi.freeVars []).contains v)
        && !((Circ.loopBinders b).contains v)
        && Circ.revCostOk b
  | .forRangeDown _ _ b => Circ.revCostOk b
  | .cifPar v n _ _ b =>
      (n.freeVars []).all (fun s => !((Circ.loopBinders b).contains s))
        && !((n.freeVars []).contains v)
        && !((Circ.loopBinders b).contains v)
        && Circ.revCostOk b
  | _ => true

/-- ★ **PLACEMENT PRESERVES THE LOOP BINDERS.**  `Circ.place` maps WIRE expressions and leaves
    every loop binder and bound untouched ("BOUNDS ARE NOT WIRES; only the body is placed"), so a
    placed term binds exactly what its source bound.  ⚠ The `embed` arm DROPS its node — `place`
    composes the shift into the map — and that is still fine here, because
    `loopBinders (.embed o b) = loopBinders b`. -/
theorem Circ.loopBinders_place : ∀ (b c : Circ) (m : MapExpr),
    Circ.place m b = some c → c.loopBinders = b.loopBinders := by
  intro b
  induction b with
  | skip | X _ | H _ | CX _ _ | CCX _ _ _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ _ =>
      intro c m h
      simp only [Circ.place] at h
      -- Every base case yields a LEAF for `c`, so both sides are the leaf value; the three shapes
      -- are: a constant `some`, an `Option.map`, and a multi-way `match`.
      first
        | (cases h; rfl)
        | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl)
        -- ⚠ THE SUCCESS BRANCH MUST BE TRIED FIRST.  `exact absurd h (by simp)` SUCCEEDS
        -- structurally on the success branch too and leaves `¬ CX a' b' = c` behind, which `first`
        -- does not backtrack out of.  `simp at h` closes the refusal branches by itself.
        | (simp at h)
        | (split at h <;>
             first
               | (simp only [Option.some.injEq] at h; subst h;
                  simp [Circ.loopBinders, Circ.revCostOk])
               | (simp at h))
  | cif c0 b ih =>
      intro c m h
      simp only [Circ.place] at h
      -- ⚠ NO `m.apply c0` SPLIT.  A placement does not touch a record slot (2026-08-31); the
      --   guard rides through unchanged and only the body is placed.
      cases hb : Circ.place m b with
      | none => rw [hb] at h; simp at h
      | some b' =>
          rw [hb] at h
          simp only [Option.map, Option.some.injEq] at h
          subst h
          simp only [Circ.loopBinders]
          exact ih b' m hb
  | ctrl c0 b ih =>
      intro c m h
      simp only [Circ.place] at h
      -- ★ a `ctrl`'s index IS a qubit wire, so it DOES move — unlike the `cif` guard above.
      cases hq : m.apply c0 with
      | none => rw [hq] at h; simp at h
      | some c' =>
          cases hb : Circ.place m b with
          | none => rw [hq, hb] at h; simp at h
          | some b' =>
              rw [hq, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.loopBinders]
              exact ih b' m hb
  | embed o b ih =>
      intro c m h
      simp only [Circ.place] at h
      cases hm : m.comp (MapExpr.shift o) <;> rw [hm] at h
      · exact absurd h (by simp)
      · simp only [Circ.loopBinders, ih c _ h]
  | ite p a b iha ihb =>
      intro c m h
      simp only [Circ.place] at h
      cases ha : Circ.place m a with
      | none => rw [ha] at h; simp at h
      | some a' =>
          cases hb : Circ.place m b with
          | none => rw [ha, hb] at h; simp at h
          | some b' =>
              rw [ha, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.loopBinders]
              rw [iha a' m ha, ihb b' m hb]
  | seq a b iha ihb =>
      intro c m h
      simp only [Circ.place] at h
      cases ha : Circ.place m a with
      | none => rw [ha] at h; simp at h
      | some a' =>
          cases hb : Circ.place m b with
          | none => rw [ha, hb] at h; simp at h
          | some b' =>
              rw [ha, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.loopBinders]
              rw [iha a' m ha, ihb b' m hb]
  | forRange v lo hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.loopBinders, ih c' m hc']
  | forRangeH v lo hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.loopBinders, ih c' m hc']
  | forRangeDown v hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.loopBinders, ih c' m hc']
  | cifPar v n c0 q b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.loopBinders, ih c' m hc']

/-- ★★ **PLACEMENT PRESERVES REVERSAL-SAFETY.**  This is the obligation the `.inv` widening
    CREATES: `Circ.costN?`'s `.inv` arm now reads `revCostOk` of its body, so a theorem relating
    `costN?` of a PLACED term to `costN?` of its source needs the guard to survive placement.  It
    does, and for the same reason as `loopBinders_place`: `place` touches wires, and every clause
    of `revCostOk` reads binders and BOUNDS. -/
theorem Circ.revCostOk_place : ∀ (b c : Circ) (m : MapExpr),
    Circ.place m b = some c → c.revCostOk = b.revCostOk := by
  intro b
  induction b with
  | skip | X _ | H _ | CX _ _ | CCX _ _ _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ _ =>
      intro c m h
      simp only [Circ.place] at h
      -- Every base case yields a LEAF for `c`, so both sides are the leaf value; the three shapes
      -- are: a constant `some`, an `Option.map`, and a multi-way `match`.
      first
        | (cases h; rfl)
        | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl)
        -- ⚠ THE SUCCESS BRANCH MUST BE TRIED FIRST.  `exact absurd h (by simp)` SUCCEEDS
        -- structurally on the success branch too and leaves `¬ CX a' b' = c` behind, which `first`
        -- does not backtrack out of.  `simp at h` closes the refusal branches by itself.
        | (simp at h)
        | (split at h <;>
             first
               | (simp only [Option.some.injEq] at h; subst h;
                  simp [Circ.loopBinders, Circ.revCostOk])
               | (simp at h))
  | cif c0 b ih =>
      intro c m h
      simp only [Circ.place] at h
      -- ⚠ NO `m.apply c0` SPLIT — see the `loopBinders` twin above.
      cases hb : Circ.place m b with
      | none => rw [hb] at h; simp at h
      | some b' =>
          rw [hb] at h
          simp only [Option.map, Option.some.injEq] at h
          subst h
          simp only [Circ.revCostOk]
          exact ih b' m hb
  | ctrl c0 b ih =>
      intro c m h
      simp only [Circ.place] at h
      -- ★ a `ctrl`'s index IS a qubit wire, so it DOES move — unlike the `cif` guard above.
      cases hq : m.apply c0 with
      | none => rw [hq] at h; simp at h
      | some c' =>
          cases hb : Circ.place m b with
          | none => rw [hq, hb] at h; simp at h
          | some b' =>
              rw [hq, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.revCostOk]
              exact ih b' m hb
  | embed o b ih =>
      intro c m h
      simp only [Circ.place] at h
      cases hm : m.comp (MapExpr.shift o) <;> rw [hm] at h
      · exact absurd h (by simp)
      · simp only [Circ.revCostOk, ih c _ h]
  | ite p a b iha ihb =>
      intro c m h
      simp only [Circ.place] at h
      cases ha : Circ.place m a with
      | none => rw [ha] at h; simp at h
      | some a' =>
          cases hb : Circ.place m b with
          | none => rw [ha, hb] at h; simp at h
          | some b' =>
              rw [ha, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.revCostOk]
              rw [iha a' m ha, ihb b' m hb]
  | seq a b iha ihb =>
      intro c m h
      simp only [Circ.place] at h
      cases ha : Circ.place m a with
      | none => rw [ha] at h; simp at h
      | some a' =>
          cases hb : Circ.place m b with
          | none => rw [ha, hb] at h; simp at h
          | some b' =>
              rw [ha, hb] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [Circ.revCostOk]
              rw [iha a' m ha, ihb b' m hb]
  | forRange v lo hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.revCostOk, ih c' m hc', Circ.loopBinders_place b c' m hc']
  | forRangeH v lo hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.revCostOk, ih c' m hc', Circ.loopBinders_place b c' m hc']
  | forRangeDown v hi b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.revCostOk, ih c' m hc']
  | cifPar v n c0 q b ih =>
      intro c m h
      simp only [Circ.place, Option.map_eq_some_iff] at h
      obtain ⟨c', hc', rfl⟩ := h
      simp only [Circ.revCostOk, ih c' m hc', Circ.loopBinders_place b c' m hc']


/-- **Cost of a circuit under `n` accumulated quantum controls.**

    One function rather than two, because `cost?` and "cost under a control" differ only in `n`,
    and keeping them separate is what let their domains drift apart: an earlier split version
    refused nested `ctrl` (which `Gate.ctrlBy` accepts, so `Circ.ctrl a (Circ.ctrl b (X q))`
    lowered fine yet had no cost) and refused `Rz` under a control, which silently zeroed every
    `CZ` and `cphase` — both defined as `ctrl _ (Rz _ _)`.

    A control RAISES the gate class: `X ↦ CX` stays Clifford but `CX ↦ CCX` is seven T. Costing
    the body unchanged under-counts every controlled `CX` by a whole Toffoli, the wrong direction
    in a repo whose deliverable is a Toffoli count. -/
def Circ.costN? (n : Nat) (env : VarEnv) (aenv : ArrEnv) : Circ → Option Cost
  | .skip        => some {}
  | .X _         => xCtrlCost n
  | .CX _ _      => xCtrlCost (n + 1)
  | .CCX _ _ _   => xCtrlCost (n + 2)
  | .H _         => hCtrlCost n
  | .Rz _ k      =>
      match n with
      | 0     => some (rzCost (k.eval env aenv))
      | 1     => some (crzCost (k.eval env aenv))
      | m + 2 => some (rzCtrlCost m)
  | .measure _ _ => if n == 0 then some { meas := 1 } else none
  | .prim _ _    => none
  | .call _ _ _    => none
  -- ★★ REVERSAL PRESERVES THE TALLY, so an `.inv` over a reversal-safe body costs its body.  This
  -- arm used to be `none` outright, which made `Circ.costSym` REFUSE every uncompute — the reason
  -- `FormalRV/QParamSpec/Grover.lean`'s `grover_R_count_symbolic` is open, since `mcz` uncomputes its
  -- AND-chain with `.inv`.  The guard is not decoration: `revCostOk` is FALSE on a nested `.inv`
  -- and on a loop whose bounds read a rebound name, and on those `Circ.reverse` really does change
  -- the tally.
  | .cif _ b     => if n == 0 then b.costN? 0 env aenv else none
  -- ★★ A RECORD PARITY CHARGES ITS BODY ONCE — the compiler emits one classical `parity` step and
  --   ONE `when`, and a `when` charges its body unconditionally.  This arm is why `cifPar` is a
  --   constructor (RECORD_PARITY_GUARD.md §7): its per-record lowering would charge the body once
  --   per selected record, a table-dependent count of an operation that runs once.  Unlike `cif` it
  --   is priced at every control depth: its body is a `Circ.parBody` leaf, which has a price there.
  --   The body sits under the binder like every other `cifPar` arm, so it is charged as the
  --   ONE-TRIP loop `v ∈ [0, 1)` — exactly `forRange v 0 1 b`'s fold — which is what lets every
  --   loop lemma (the symbolic walk's soundness, environment congruence, substitution) apply as is.
  | .cifPar v _ _ _ b =>
      (List.range 1).foldl
        (fun acc k =>
          match acc, b.costN? n ((v, (GExpr.lit 0).eval env aenv + k) :: env) aenv with
          | some x, some y => some (x + y)
          | _, _ => none)
        (some {})
  | .ctrl _ b    => b.costN? (n + 1) env aenv
  | .embed _ b   => b.costN? n env aenv
  | .ite p a b   => if p.eval env aenv then a.costN? n env aenv else b.costN? n env aenv
  | .seq a b     =>
      match a.costN? n env aenv, b.costN? n env aenv with
      | some x, some y => some (x + y)
      | _, _ => none
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, b.costN? n ((v, lo.eval env aenv + k) :: env) aenv with
          | some x, some y => some (x + y)
          | _, _ => none)
        (some {})
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, b.costN? n ((v, k) :: env) aenv with
          | some x, some y => some (x + y)
          | _, _ => none)
        (some {})

/-- Legacy name: cost of a body under ONE extra control. -/
def Circ.ctrlCost? (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option Cost := c.costN? 1 env aenv

/-- **Cost of a program, or `none`.**  Zero accumulated controls.

    A `prim`, an un-inlined `call` or an unresolved `inv` makes the whole cost `none` — an opaque
    named unitary must never read as a silent zero.  `cost?` is all-or-nothing: a caller gets a
    complete total or `none`, never a partial one. -/
def Circ.cost? (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option Cost := c.costN? 0 env aenv

/-- The cost tally is defined (no `prim` / `call` / `inv` anywhere). -/
def Circ.costDefined (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Bool :=
  (c.cost? env aenv).isSome

/-- Cost of a program, with `{}` as the explicit default. Pair every use with a
    `#guard c.costDefined env aenv`; `cost?` is the honest form. -/
def Circ.cost (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Cost := (c.cost? env aenv).getD {}

/-! ### §9c. ★★★ THE AGREEMENT PINS — NOTHING THAT WAS `some` MOVED.

The 2026-08-20 widening (§9a) is a pure `none → some` extension at THREE leaf arms — `xCtrlCost`
at `n ≥ 3`, `.H` at `n ≥ 1`, `.Rz` at `n ≥ 2`.  Every arm that already returned a value returns
the SAME value, and these are the `rfl` pins that say so.  They are load-bearing: every existing
cost theorem in the tree is a consequence of these numbers, so if one moved the build goes red
HERE rather than in review.

★ The three `xCtrlCost` pins are the strongest evidence that the new formula EXTENDS the old
rather than replacing it — `xCtrlCost 2` is now the `k = 0` instance of the general recursion, so
the frozen Toffoli price falls OUT of the block arithmetic instead of being a hand-written case.

⚠ Not pinned here because they are textually unchanged and pinned by their own consumers:
`rzCost`, `crzCost`, `Cost.add`, and every structural arm (`.skip`, `.seq`, `.ite`, `.embed`,
`.ctrl`, `.cif`-at-0, `.measure`-at-0, `.inv`, the three loop arms). -/

/-- `X` at zero controls — FROZEN. -/
theorem xCtrlCost_zero : xCtrlCost 0 = some { cliff := 1 } := rfl

/-- `CX` — FROZEN. -/
theorem xCtrlCost_one : xCtrlCost 1 = some { cliff := 1 } := rfl

/-- ★ `CCX` — FROZEN, and now the `k = 0` instance of `ctrlBlocks`. -/
theorem xCtrlCost_two : xCtrlCost 2 = some { t := 7, toff := 1 } := rfl

/-- `H` at zero controls — FROZEN. -/
theorem hCtrlCost_zero : hCtrlCost 0 = some { cliff := 1 } := rfl

/-- ★★ **THE WIDENING IS CONSERVATIVE ON `xCtrlCost`'s OLD DOMAIN.**  Stated as an inclusion over
    the old domain `{0, 1, 2}` — which is exactly what "no published number moved" means for the
    arm that carried three quarters of the tree's cost equations. -/
theorem xCtrlCost_agrees_on_old_domain :
    ∀ n, n ≤ 2 → xCtrlCost n = (match n with
      | 0 => some ({ cliff := 1 } : Cost)
      | 1 => some { cliff := 1 }
      | _ => some { t := 7, toff := 1 }) := by
  intro n hn
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- `H`'s cost at zero controls, through the walk. -/
theorem costN?_H_zero (q : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.H q).costN? 0 env aenv = some { cliff := 1 } := rfl

/-- `Rz`'s indexed cost at zero controls, through the walk. -/
theorem costN?_Rz_zero (q k : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.Rz q k).costN? 0 env aenv = some (rzCost (k.eval env aenv)) := rfl

/-- `Rz`'s indexed cost at ONE control, through the walk — still `crzCost`, still index-sensitive.
    Only `n ≥ 2` is new. -/
theorem costN?_Rz_one (q k : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.Rz q k).costN? 1 env aenv = some (crzCost (k.eval env aenv)) := rfl

/-! ### §9d. THE NEW VALUES, pinned so a later edit to `ctrlBlocks` cannot move them silently. -/

/-- ★ **A CONTROLLED TOFFOLI COSTS 6 TOFFOLIS AND 9 CONTROLLED ROTATIONS — NO ANCILLA.**
    (Contrast `Descent/CtrlElim.lean`'s `R_CtrlCCX`: 3 Toffolis with a BORROWED ANCILLA.  That is
    a different circuit and `toBaseCom` does not emit it.) -/
theorem xCtrlCost_three : xCtrlCost 3 = some { t := 42, toff := 6, cliff := 18, rot := 36 } := rfl

theorem xCtrlCost_four : xCtrlCost 4 = some { t := 378, toff := 54, cliff := 180, rot := 360 } := rfl

theorem xCtrlCost_five :
    xCtrlCost 5 = some { t := 3528, toff := 504, cliff := 1692, rot := 3384 } := rfl

theorem hCtrlCost_one : hCtrlCost 1 = some { cliff := 2, rot := 4 } := rfl

theorem hCtrlCost_two : hCtrlCost 2 = some { t := 14, toff := 2, cliff := 8, rot := 16 } := rfl

theorem hCtrlCost_three : hCtrlCost 3 = some { t := 140, toff := 20, cliff := 68, rot := 136 } := rfl

theorem rzCtrlCost_zero : rzCtrlCost 0 = { t := 14, toff := 2, cliff := 6, rot := 12 } := rfl

theorem rzCtrlCost_one : rzCtrlCost 1 = { t := 126, toff := 18, cliff := 60, rot := 120 } := rfl

/-- ★★ **THE THREE WIDENED ARMS ARE NOW TOTAL.**  Together with the `.CCX`/`.CX` offsets this is
    what makes `FormalRV.QParamSpec.Norm.cost_is_total_on_lowerable` reachable: no leaf the compiler
    accepts is refused by depth any more.  The `none`s that remain — `.prim`, `.call`,
    `.measure`/`.cif` under a control — are refusals the LOWERING shares. -/
theorem xCtrlCost_isSome (n : Nat) : (xCtrlCost n).isSome := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- ★ An admitted record-parity body (`Circ.parBody`) has a price at EVERY control depth — which is
    why `costN?` can charge a `cifPar` at the ambient depth. -/
theorem Circ.costN?_isSome_of_parBody {b : Circ} (hb : Circ.parBody b = true)
    (n : Nat) (env : VarEnv) (aenv : ArrEnv) : (b.costN? n env aenv).isSome = true := by
  match b, hb with
  | .X _, _ => exact xCtrlCost_isSome n
  | .CX _ _, _ => exact xCtrlCost_isSome (n + 1)
  | .Rz _ _, _ =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
  | .ctrl _ (.Rz _ _), _ =>
      match n with
      | 0 => rfl
      | _ + 1 => rfl

theorem hCtrlCost_isSome (n : Nat) : (hCtrlCost n).isSome := by
  match n with
  | 0 => rfl
  | _ + 1 => rfl

/-- `blocksCost` never charges a measurement — the control compiler emits unitaries only.  Consumed
    by `GE2021/IdealQFT/Cost.lean`, whose `meas = 0` lemmas used to close on the `none` arms. -/
@[simp] theorem blocksCost_meas (p : Nat × Nat) : (blocksCost p).meas = 0 := by
  obtain ⟨r, x⟩ := p; rfl

@[simp] theorem xCtrlCost_meas_eq_zero {n : Nat} {c : Cost} (h : xCtrlCost n = some c) :
    c.meas = 0 := by
  match n, h with
  | 0, h => cases h; rfl
  | 1, h => cases h; rfl
  | _ + 2, h => cases h; exact blocksCost_meas _

@[simp] theorem hCtrlCost_meas_eq_zero {n : Nat} {c : Cost} (h : hCtrlCost n = some c) :
    c.meas = 0 := by
  match n, h with
  | 0, h => cases h; rfl
  | _ + 1, h => cases h; exact blocksCost_meas _

@[simp] theorem rzCtrlCost_meas (k : Nat) : (rzCtrlCost k).meas = 0 := blocksCost_meas _

section GroundnessControls

/-! ⚠⚠ **A GUARD WITH NO NEGATIVE CONTROL IS A GUARD NOBODY CAN TRUST.**  Both directions are
checked here, on terms small enough that nothing about them is in doubt. -/

/-- ⚠⚠ **THE NEGATIVE CONTROL — call-free, and NOT ground.**  A free name in a loop BOUND. -/
private def freeLoopBound : Circ :=
  Circ.forRange "i" (GExpr.lit 0) (GExpr.var "nope") (Circ.X (GExpr.lit 0))

-- ⚠ `hasCall` ACCEPTS it — this is the defect, exhibited.
#guard freeLoopBound.hasCall = false
-- ★ …and `groundClosed` REFUSES it.  If this line ever reads `true`, the guard is dead.
#guard freeLoopBound.groundClosed = false
-- ★★ AND THE NUMBER IT LETS THROUGH IS WRONG, NOT MERELY UNKNOWN — zero trips, silently.
#guard (Circ.cost? [] [] freeLoopBound).map (fun c => c.cliff) = some 0
#guard (Circ.cost? [("nope", 7)] [] freeLoopBound).map (fun c => c.cliff) = some 7
-- ★ …and under the environment that SUPPLIES `nope`, `groundIn` accepts — `known` is the point.
#guard freeLoopBound.groundIn ["nope"] = true

/-- ⚠ THE SECOND NEGATIVE CONTROL — a free name in a WIRE index.  The cost is right and the
    WIRES are wrong, which is the `qclaCtrlInPlace` shape. -/
private def freeWireIndex : Circ := Circ.X (GExpr.var "nope")

#guard freeWireIndex.hasCall = false
#guard freeWireIndex.groundClosed = false
#guard (Circ.cost? [] [] freeWireIndex).map (fun c => c.cliff) = some 1   -- cost blind to it
#guard Circ.wires [] [] freeWireIndex = [0]                              -- wire silently `0`

/-- ★ THE POSITIVE CONTROL — a genuinely ground term is ACCEPTED, so the guard is not
    vacuously-false.  ⚠ Without this the two `= false` lines above would also pass on a `groundIn`
    that returned `false` for everything. -/
private def reallyGround : Circ :=
  Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 3) (Circ.X (GExpr.var "i"))

#guard reallyGround.hasCall = false
#guard reallyGround.groundClosed = true
#guard (Circ.cost? [] [] reallyGround).map (fun c => c.cliff) = some 3

-- ⚠ AND A CALL IS STILL REFUSED — `groundIn` did not lose the half `hasCall` already had.
#guard (Circ.call "anything" [] MapExpr.idM).groundClosed = false

end GroundnessControls

/-! ## §10. Instantiation — the parametric ⟶ concrete boundary -/

/-- **Instantiate**: inline calls, resolve `ite`, unroll loops at concrete bounds, and resolve
    `inv` by reversing the ALREADY-inlined body. This is the boundary between the PARAMETRIC
    program (what gets frozen and hashed) and a CONCRETE circuit (what can be run, counted or
    compared). It is required — not merely convenient — because a recursive gadget whose depth
    is a symbolic expression (the QROM's `w[s]`) can never have its base-case guard resolved
    until the loops around it are concrete. `fuel` bounds nesting depth only.

    Unlike `expand` (which works without an environment and is therefore hygiene-by-naming-
    convention), this is capture-SAFE: call arguments are evaluated to literals before
    substitution, so no free variable ever crosses into a callee that rebinds it. -/
def Circ.instantiate (genv : GadgetEnv) (aenv : ArrEnv) : Nat → VarEnv → Circ → Circ
  | 0,      _,   c => c
  | fuel+1, env, c =>
    match c with
    | .call n args m =>
        -- ★★ A REVERSED CALL RESOLVES BY INLINING THE FORWARD GADGET AND REVERSING THE RESULT —
        -- the ordering, BY CONSTRUCTION.  The body is present before `Circ.reverse` touches it, so the
        -- case `Circ.reverse` cannot handle (reversing an un-expanded call) never arises, and
        -- `Circ.reverse` flips any NESTED calls so the direction carries on down.
        match genv.find (if isRev n then dropRev n else n) with
        | some d =>
            let args' := args.map (fun e => GExpr.lit (e.eval env aenv))
            let body := d.body.substE (d.params.zip args')
            let inst := Circ.instantiate genv aenv fuel env
              -- ⚠⚠⚠ THE FALLBACK STRIPS THE MARKER, AND IT MUST.  When `Circ.place` REFUSES, this
              -- hands the un-inlined call back to the RECURSION.  If it kept the `!rev!` prefix
              -- the inner step would flip the direction AGAIN, and the outer flip below would
              -- flip it a third time — so the result would depend on the PARITY OF REMAINING FUEL
              -- (measured: true,false,true,false,… at fuel 0,1,2,3).  Handing back the FORWARD
              -- call means the inner recursion adds no reversal of its own and the single outer
              -- flip applies exactly once.  This is surface-reachable: `FormalRV/QParamSpec/Parser.lean`
              -- makes a placement MANDATORY on every `uncompute`.
              (if m.isId then body else
                (Circ.place (m.freeze env aenv) body).getD
                  (.call (if isRev n then dropRev n else n) args m))
            -- ★★★ INSTANTIATE FULLY, *THEN* `Circ.reverse` — byte-for-byte what the deleted `.inv`
            -- node's arm did.  Reversing the INSTANTIATED body rather than the source body is what
            -- makes the migration TERM-PRESERVING; the other order gives the same circuit with the
            -- loop's `skip` seed at the opposite end, and with ~1900 `rfl`s downstream "same
            -- circuit" is not good enough.
            -- ⚠ CORRECTION 2026-08-17: this comment used to read "no calls remain in `inst`: it is
            -- fully instantiated".  THAT IS FALSE — `instantiate`'s `| 0, _, c => c` arm returns
            -- the argument untouched, so at low fuel the raw body reaches `Circ.reverse` with its
            -- calls intact.  It is no longer a defect only because `reverse`'s `.call` arm now
            -- FLIPS rather than silently forwarding; before the merge, shipped code was correct by
            -- luck of the fuel constant (400) against a measured requirement of 13.
            if isRev n then Circ.reverse inst else inst
        | none   => .call n args m
    | .prim n args => .prim n (args.map (fun e => GExpr.lit (e.eval env aenv)))
    | .ite p a b =>
        if p.eval env aenv then Circ.instantiate genv aenv fuel env a
        else Circ.instantiate genv aenv fuel env b
    | .seq a b   => .seq (Circ.instantiate genv aenv fuel env a)
                         (Circ.instantiate genv aenv fuel env b)
    | .cif c b   => .cif (.lit (c.eval env aenv)) (Circ.instantiate genv aenv fuel env b)
    -- ★★ AN ADMITTED PARITY STAYS ONE NODE.  Its count is literalised and its per-record record
    --   index and selection become literal tables over the binder, so `costN?` still charges the
    --   body once and the lowering is the per-record chain it always was.  A body that is not a
    --   parity leaf, or reads the binder, keeps the per-record `cif` chain (the image of
    --   `forRange v 0 n (ite q (cif c b) skip)`): the only form whose meaning survives there.
    | .cifPar v n c q b =>
        if Circ.parBody b && !((Circ.freeVars [] b).contains v) then
          .cifPar v (.lit (n.eval env aenv))
            (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k => c.eval ((v, k) :: env) aenv))
            (.nonzero (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k =>
              if q.eval ((v, k) :: env) aenv then 1 else 0)))
            (Circ.instantiate genv aenv fuel env b)
        else
        (List.range (n.eval env aenv)).foldl
          (fun acc k => .seq acc
            (if q.eval ((v, k) :: env) aenv
             then .cif (.lit (c.eval ((v, k) :: env) aenv)) (Circ.instantiate genv aenv fuel ((v, k) :: env) b)
             else .skip)) .skip
    | .ctrl q b  => .ctrl (.lit (q.eval env aenv)) (Circ.instantiate genv aenv fuel env b)
    | .embed o b => .embed (.lit (o.eval env aenv)) (Circ.instantiate genv aenv fuel env b)
    | .forRange v lo hi b =>
        let l := lo.eval env aenv
        let h := hi.eval env aenv
        (List.range (h - l)).foldl
          (fun acc k => .seq acc (Circ.instantiate genv aenv fuel ((v, l + k) :: env) b)) .skip
    | .forRangeH v lo hi b =>
        let l := lo.eval env aenv
        let h := hi.eval env aenv
        (List.range (h - l)).foldr
          (fun k acc => .seq (Circ.instantiate genv aenv fuel ((v, l + k) :: env) b) acc) .skip
    | .forRangeDown v hi b =>
        ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => .seq acc (Circ.instantiate genv aenv fuel ((v, k) :: env) b)) .skip
    | .X q       => .X (.lit (q.eval env aenv))
    | .CX a b    => .CX (.lit (a.eval env aenv)) (.lit (b.eval env aenv))
    | .CCX a b d => .CCX (.lit (a.eval env aenv)) (.lit (b.eval env aenv)) (.lit (d.eval env aenv))
    | .H q       => .H (.lit (q.eval env aenv))
    | .Rz q k    => .Rz (.lit (q.eval env aenv)) (.lit (k.eval env aenv))
    | .measure q c => .measure (.lit (q.eval env aenv)) (.lit (c.eval env aenv))
    | .skip      => .skip
    -- inline and resolve the body FIRST, reverse the RESULT.  Reversing before inlining
    -- silently yields the forward circuit, because `reverse` cannot enter a `call`.

end FormalRV.Shor.Program.GateLang

-- reparse-2026-08-29

