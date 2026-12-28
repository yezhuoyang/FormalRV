import FormalRV.QParamQEC.File
import FormalRV.QParam.GateLang

/-!
# Translation of source parameter expressions into QEC index expressions

This module translates source parameter expressions into QEC index expressions: `ofGExpr` translates one
expression, `ofGExprs` a list (stopping at the first refusal), `ofGPred` a parameter predicate into a 0/1
loop guard, and `refuse` reports an unsupported constructor. Variables, natural literals, addition,
truncated subtraction, multiplication, powers, division, remainder, and table reads map directly.
`ifLt` uses a 0/1 Iverson bracket to select one branch. All three source predicates (`isZero`,
`nonzero`, `testBit`) have derived bracket expressions; `testBit c n` compares `(c / 2^n) % 2` with 1.
A nested runtime record-band read is refused, since the target index algebra has no runtime register.
The OCaml source expression type additionally has a bounded-sum constructor for resource columns; that
constructor also has no index image.

## Arithmetic and environments

Both Lean evaluators use Nat arithmetic, including `a / 0 = 0` and `a % 0 = a`. The OCaml `idx_eval`
witness helper instead raises for a zero divisor and uses machine integers; agreement with that helper
requires defined, nonoverflowing arithmetic. This module does not change it.

Scalar and table environments must be supplied by consumers. Lean's evaluators default an unbound scalar
or table element to zero, so evaluation alone does not establish that a file's parameters were bound.
The translation preserves expression trees and does not use ring identities for truncated subtraction.
`ifLt` duplicates its guard expressions, so nested guards can increase target syntax size even though
the bracket semantics remains exact.

Definitions are kept here; `OfGExprPins` supplies finite evaluator controls and the existing general
Iverson-bracket lemmas. These are distinct from whole-compiler correctness.
-/

namespace FormalRV.QParamQEC

open FormalRV.QEC.Parametric

open FormalRV.QParamQEC.File (ltI eqI notI)
open FormalRV.Shor.Program.GateLang (GExpr GPred)

/-- Report an unsupported constructor and its offending expression. -/
def refuse (ctor reason offender : String) : Except String IdxExpr :=
  .error (ctor ++ " REFUSED — " ++ reason ++ ".  At: " ++ offender)

/-- Translate an index expression, propagating an unsupported runtime record read. -/
def ofGExpr : GExpr → Except String IdxExpr
  | .var s   => .ok (.var s)
  | .lit n   => .ok (.lit n)
  | .add a b => do return .add (← ofGExpr a) (← ofGExpr b)
  | .sub a b => do return .sub (← ofGExpr a) (← ofGExpr b)
  | .mul a b => do return .mul (← ofGExpr a) (← ofGExpr b)
  | .pow a b => do return .pow (← ofGExpr a) (← ofGExpr b)

  | .div a b => do return .div (← ofGExpr a) (← ofGExpr b)
  | .mod a b => do return .mod (← ofGExpr a) (← ofGExpr b)

  | .idx n i => do return .arr n (← ofGExpr i)
  -- the one carrier: a table maximum is its own image
  | .tableMax n b => do return .tableMax n (← ofGExpr b)
  -- The derived arm.  `ltI x y * a + (1 - ltI x y) * b`; see §C and `ifLt_image_eval`.
  | .ifLt x y a b => do
      let x' ← ofGExpr x
      let y' ← ofGExpr y
      let a' ← ofGExpr a
      let b' ← ofGExpr b
      let g := ltI x' y'
      return .add (.mul g a') (.mul (notI g) b')

  | .recBand lo hi st =>
      refuse "recBand" "a record band read is the decoding of a RUN-TIME REGISTER and `IdxExpr` has no register — approximating it with a literal is the silent-wrong-index failure this module refuses by design"
        (GExpr.pretty (.recBand lo hi st))

/-- Translate a parameter predicate into a 0/1 loop guard, or propagate an operand refusal. -/
def ofGPred : GPred → Except String IdxExpr
  | .isZero e  => do return eqI (← ofGExpr e) (.lit 0)

  | .nonzero e => do return ltI (.lit 0) (← ofGExpr e)

  | .testBit c n => do
      let c' ← ofGExpr c
      let n' ← ofGExpr n
      return eqI (.mod (.div c' (.pow (.lit 2) n')) (.lit 2)) (.lit 1)

/-- Translate the entire expression list, stopping at the first refusal. -/
def ofGExprs (es : List GExpr) : Except String (List IdxExpr) := es.mapM ofGExpr

end FormalRV.QParamQEC
