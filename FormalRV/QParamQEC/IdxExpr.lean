import FormalRV.Core.Symbolic.NExpr
import FormalRV.Core.Symbolic.EvalSimpCore

/-!
# The `.qec` index expression `IdxExpr`

This module defines `IdxExpr`, the index algebra of the `.qec` language, as an `abbrev` of
`FormalRV.Core.Symbolic.NExpr`, with the constructor names this layer uses (`arr` for a table read, an
alias of `idx`) and its evaluator equations (`eval_lit`, `eval_add`, `eval_arr`, ...) and printer
(`fmt`, `pretty`) re-exported. The namespace stays `FormalRV.QEC.Parametric`, so every existing
`(lo hi : IdxExpr)` in `QEC/`, `System/` and `Audit/` keeps resolving.

The single carrier is described in `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.1. Renaming the
namespace would not fail loudly: in a file that opens only the old namespace, auto-binding turns the
unresolved `IdxExpr` into an implicit variable and the error surfaces far from the cause.

Layering: `QEC/Kernel/Syntax.lean` uses `IdxExpr` for the indices of `QECStmt`, so the QEC kernel
depends on this module; it in turn imports only `FormalRV.Core.Symbolic` modules, which the rule
that `FormalRV/QEC/` may not import `FormalRV.Shor.*` permits.

The union carrier has two constructors the `.qec` grammar never writes, `ifLt` (the conditional of
a multi-band wire map) and `recBand` (a record band read as a value); an exhaustive match in this
layer handles them like any other arm, and `fmt` prints them always bracketed, in the program
dialect's spellings, so a listing that carried one would still round-trip. `fmt` is
precedence-driven (left operands at the operator's level, right operands one level tighter), and
`FormalRV/QParamSys/RoundTrip.lean` checks it against its reader.
-/

namespace FormalRV.QEC.Parametric

/-! ## §1. Symbolic index expressions.

Named loop variables and symbolic offsets — not de Bruijn indices.  This is forced by the
printability requirement: `sd3[j+1]` is checkable by a human, `sd3[#0+1]` is not. -/

/-- The `.qec` index expression: the one carrier.  Constructors: `lit var add sub mul pow arr
(= idx) div mod tableMax ifLt recBand`; `Nat` semantics throughout (`x / 0 = 0`, `x % 0 = x`,
truncated subtraction, an unbound name or table reads `0`). -/
abbrev IdxExpr : Type := FormalRV.Core.Symbolic.NExpr

namespace IdxExpr

/-! The constructor names of the carrier, as real declarations in this namespace (a
`@[match_pattern]` abbreviation resolves in patterns and in terms, and — unlike an `export` alias —
through a restricted `open … (IdxExpr)`).  The binders are typed `IdxExpr`, not `NExpr`: field
notation on a receiver typed `IdxExpr` (`recE.add x`) accepts a function only if one of its
parameters is typed literally like the receiver. -/
@[match_pattern] abbrev var (s : String) : Core.Symbolic.NExpr := FormalRV.Core.Symbolic.NExpr.var s
@[match_pattern] abbrev lit (n : Nat) : Core.Symbolic.NExpr := FormalRV.Core.Symbolic.NExpr.lit n
@[match_pattern] abbrev add (a b : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.add a b
@[match_pattern] abbrev sub (a b : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.sub a b
@[match_pattern] abbrev mul (a b : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.mul a b
@[match_pattern] abbrev div (a b : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.div a b
@[match_pattern] abbrev pow (a b : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.pow a b
@[match_pattern] abbrev mod (a b : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.mod a b
@[match_pattern] abbrev idx (name : String) (i : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.idx name i
@[match_pattern] abbrev ifLt (x y a b : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.ifLt x y a b
@[match_pattern] abbrev tableMax (name : String) (bound : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.tableMax name bound
@[match_pattern] abbrev recBand (lo hi stride : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.recBand lo hi stride
/-- the `.qec` layer's spelling of the table read -/
@[match_pattern] abbrev arr (name : String) (i : IdxExpr) : FormalRV.Core.Symbolic.NExpr :=
  FormalRV.Core.Symbolic.NExpr.idx name i

-- Reference finite table maximum (`FormalRV.Core.Symbolic.tableMaximum`); no monotonicity of the
-- supplied table is assumed.
export FormalRV.Core.Symbolic (tableMaximum)

/-- Instantiate the parameters.  Truncated subtraction, matching `Nat`.  The one evaluator,
`FormalRV.Core.Symbolic.NExpr.eval`, on this layer's function environment; `aenv` is defaulted, so every
existing call site compiles unchanged; `simp [nexpr_eval, …]` (the equations below) gives
every proof the shapes it was written against.  A token, not a declaration, for the reason
`GateLang.lean` gives: every spelling elaborates to the one constant.
An unbound table reads `0`, exactly as an unbound `var` does.  That is a silent default and the
reason `witness` must declare every table a file mentions; the parser is what refuses the gap, not
this function. -/
syntax "IdxExpr.eval" (ppSpace colGt term:max)+ : term
macro_rules | `(IdxExpr.eval $args*) => `(FormalRV.Core.Symbolic.NExpr.eval $args*)

/-! ### The evaluator's equations, in this layer's spelling and in the shapes its proofs use

`IdxExpr.eval` is a token for the one evaluator (see `GateLang.lean`); these are the arm
equations the former definition generated, spelled in `IdxExpr.eval` on both sides and, for the
table reads, in the `getD (fun _ => 0)` shape the former arms had.  Every `simp … [IdxExpr.eval,
…]` of the tree names these instead. -/
theorem eval_lit (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (n : Nat) :
    IdxExpr.eval env aenv (.lit n) = n := rfl
theorem eval_var (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (s : String) :
    IdxExpr.eval env aenv (.var s) = env s := rfl
theorem eval_add (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (a b : IdxExpr) :
    IdxExpr.eval env aenv (.add a b) = IdxExpr.eval env aenv a + IdxExpr.eval env aenv b := rfl
theorem eval_sub (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (a b : IdxExpr) :
    IdxExpr.eval env aenv (.sub a b) = IdxExpr.eval env aenv a - IdxExpr.eval env aenv b := rfl
theorem eval_mul (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (a b : IdxExpr) :
    IdxExpr.eval env aenv (.mul a b) = IdxExpr.eval env aenv a * IdxExpr.eval env aenv b := rfl
theorem eval_pow (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (a b : IdxExpr) :
    IdxExpr.eval env aenv (.pow a b) = IdxExpr.eval env aenv a ^ IdxExpr.eval env aenv b := rfl
theorem eval_div (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (a b : IdxExpr) :
    IdxExpr.eval env aenv (.div a b) = IdxExpr.eval env aenv a / IdxExpr.eval env aenv b := rfl
theorem eval_mod (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (a b : IdxExpr) :
    IdxExpr.eval env aenv (.mod a b) = IdxExpr.eval env aenv a % IdxExpr.eval env aenv b := rfl
theorem eval_arr (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (nm : String)
    (i : IdxExpr) : IdxExpr.eval env aenv (.arr nm i)
      = (((aenv.find? (fun p => p.1 == nm)).map Prod.snd).getD (fun _ => 0))
      (IdxExpr.eval env aenv i) := by
  show FormalRV.Core.Symbolic.NExpr.eval env aenv (.idx nm i) = _
  rw [FormalRV.Core.Symbolic.NExpr.eval_idx]
  unfold FormalRV.Core.Symbolic.tableOf
  cases aenv.find? (fun p => p.1 == nm) <;> rfl
theorem eval_idx (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (nm : String)
    (i : IdxExpr) : IdxExpr.eval env aenv (.idx nm i)
      = (((aenv.find? (fun p => p.1 == nm)).map Prod.snd).getD (fun _ => 0))
      (IdxExpr.eval env aenv i) :=
  eval_arr env aenv nm i
theorem eval_tableMax (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (nm : String)
    (bound : IdxExpr) :
    IdxExpr.eval env aenv (.tableMax nm bound)
      = tableMaximum (((aenv.find? (fun p => p.1 == nm)).map Prod.snd).getD (fun _ => 0))
          (IdxExpr.eval env aenv bound) := by
  show FormalRV.Core.Symbolic.NExpr.eval env aenv (.tableMax nm bound) = _
  simp only [FormalRV.Core.Symbolic.NExpr.eval]
  unfold FormalRV.Core.Symbolic.tableOf
  cases aenv.find? (fun p => p.1 == nm) <;> rfl
theorem eval_ifLt (env : String → Nat) (aenv : FormalRV.Core.Symbolic.ArrEnv) (x y a b : IdxExpr) :
    IdxExpr.eval env aenv (.ifLt x y a b)
      = if IdxExpr.eval env aenv x < IdxExpr.eval env aenv y then IdxExpr.eval env aenv
      a else IdxExpr.eval env aenv b := rfl
theorem eval_recBand (env : String → Nat) (aenv : Core.Symbolic.ArrEnv) (lo hi st : IdxExpr) :
    IdxExpr.eval env aenv (.recBand lo hi st)
      = FormalRV.Core.Symbolic.decodeRecBand (FormalRV.Core.Symbolic.recRegsOf aenv)
      (IdxExpr.eval env aenv lo) (IdxExpr.eval env aenv hi) (IdxExpr.eval env aenv st) := rfl

/-- Parenthesise when the context binds tighter than the operator. -/
def wrapP (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

/-- **Precedence-aware infix printer.**  `prec` is the binding power of the context.  Left
operands print at the operator's own level (left associativity), right operands one level tighter,
so `A - (t+1)` keeps its parentheses and `A - t + 1` does not gain any. -/
def fmt (prec : Nat) : IdxExpr → String
  | .lit n => toString n
  | .var s => s
  | .add a b => wrapP (prec > 10) (fmt 10 a ++ " + " ++ fmt 11 b)
  | .sub a b => wrapP (prec > 10) (fmt 10 a ++ " - " ++ fmt 11 b)
  | .mul a b => wrapP (prec > 20) (fmt 20 a ++ "*" ++ fmt 21 b)
  -- Nested powers are parenthesized on either side, matching the executable OCaml printer.
  -- The reader remains right-associative; the extra exponent parentheses preserve that AST.
  | .pow a b => wrapP (prec > 30) (fmt 31 a ++ "^" ++ fmt 31 b)
  -- A table read binds tighter than every operator and needs no parentheses of its own: the
  --   brackets are the delimiter.  Printed at prec 0 inside them, so `tSynth[j+1]` keeps its `+`.
  | .idx nm i => nm ++ "[" ++ fmt 0 i ++ "]"
  -- `/` and `%` bind exactly as `*` does (level 20, left associative), matching every
  -- conventional reading of `a / b * c`.  The reader's `opInfo` carries the same table.
  | .div a b => wrapP (prec > 20) (fmt 20 a ++ "/" ++ fmt 21 b)
  | .mod a b => wrapP (prec > 20) (fmt 20 a ++ "%" ++ fmt 21 b)
  -- the exact table maximum, as the OCaml `.qec` printer spells it
  | .tableMax nm b => "tablemax(" ++ nm ++ ", " ++ fmt 0 b ++ ")"
  -- the two constructors the `.qec` grammar never writes, in the program dialect's spellings,
  -- always bracketed so they cannot re-associate on the way back in
  | .ifLt x y a b =>
      "(if " ++ fmt 0 x ++ " < " ++ fmt 0 y ++ " then " ++ fmt 0 a ++ " else " ++ fmt 0 b ++ ")"
  | .recBand lo hi st => "c[" ++ fmt 0 lo ++ ", " ++ fmt 0 hi ++ " : " ++ fmt 0 st ++ ")"

/-- Top-level rendering. -/
def pretty (e : IdxExpr) : String := fmt 0 e

-- the `.qec` layer's members of the `nexpr_eval` simp set (`Core/Symbolic/EvalSimp.lean`)
attribute [nexpr_eval] eval_lit eval_var eval_add eval_sub eval_mul eval_pow eval_div eval_mod
  eval_arr eval_idx eval_tableMax eval_ifLt eval_recBand

end IdxExpr

end FormalRV.QEC.Parametric
