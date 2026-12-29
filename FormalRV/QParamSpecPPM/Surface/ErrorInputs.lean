import FormalRV.QParamSpec.QParam.QParamExpr

/-!
# Input presence for approximation bounds

This module checks input presence for approximation bounds in the specification expression language:
`check` and `Supplied` check names and binder scope, and `SExpr.evalF` stays the only numerical
evaluator. Arithmetic, explicit arrays and amplitudes, bounded sums and products, and expression
conditionals are supported (`supplied_var`, `supplied_add` and companions); function applications
are refused (`function_rejected`, `function_family_rejected`), as are missing scalars and arrays.

## Scope

The parser's `SpecParse.namesE` checks declared functions and families, but is partial, omits scalar
scope, and does not establish runtime context presence or definition-fuel adequacy; this is why
function applications are refused here. Domains of arithmetic operations and register-state
interpretation keep the language semantics; this predicate is not a numerical-domain or resource
checker.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.ErrorInputs

open FormalRV.QParamSpec

/-- A structural input check. The `bound` names are supplied by enclosing sum/product binders;
their bounds are checked before the new name enters scope. Both conditional branches are checked.
Explicit function refusal also prevents the evaluator's zero-fuel and unknown-function defaults. -/
def check (bound : List String) (c : Ctx) : SExpr → Bool
  | .var name => bound.contains name || (c.vars.map Prod.fst).contains name
  | .lit _ | .pi | .iota => true
  | .neg a | .sqrt a | .log2 a | .exp a | .sin a | .cos a
  | .isqrt a | .ilog2 a | .floorE a => check bound c a
  | .add a b | .sub a b | .mul a b | .div a b | .fdiv a b | .mod a b
  | .pow a b | .shr a b | .max a b | .min a b | .xor a b | .omega a b =>
      check bound c a && check bound c b
  | .sum name limit body | .prod name limit body =>
      check bound c limit && check (name :: bound) c body
  | .idx name i => (c.arrs.map Prod.fst).contains name && check bound c i
  | .amp name i => (c.amps.map Prod.fst).contains name && check bound c i
  | .app _ _ | .appFun _ _ _ => false
  | .bandRead _ lo hi stride =>
      check bound c lo && check bound c hi && check bound c stride
  | .iteCmp _ l r a b =>
      check bound c l && check bound c r && check bound c a && check bound c b

/-- Every scalar/family lookup is explicitly supplied, and the bound uses no deferred function
evaluation. The expression is already parsed; no alternate parser or evaluator is introduced. -/
def Supplied (c : Ctx) (e : SExpr) : Prop := check [] c e = true

instance (c : Ctx) (e : SExpr) : Decidable (Supplied c e) :=
  inferInstanceAs (Decidable (check [] c e = true))

@[simp] theorem supplied_var (c : Ctx) (name : String) :
    Supplied c (.var name) ↔ name ∈ c.vars.map Prod.fst := by
  simp [Supplied, check]

@[simp] theorem supplied_lit (c : Ctx) (n : Nat) : Supplied c (.lit n) ↔ True := iff_true_intro rfl

@[simp] theorem supplied_add (c : Ctx) (a b : SExpr) :
    Supplied c (.add a b) ↔ Supplied c a ∧ Supplied c b := by
  simp [Supplied, check]

@[simp] theorem supplied_mul (c : Ctx) (a b : SExpr) :
    Supplied c (.mul a b) ↔ Supplied c a ∧ Supplied c b := by
  simp [Supplied, check]

@[simp] theorem supplied_div (c : Ctx) (a b : SExpr) :
    Supplied c (.div a b) ↔ Supplied c a ∧ Supplied c b := by
  simp [Supplied, check]

@[simp] theorem supplied_idx (c : Ctx) (name : String) (i : SExpr) :
    Supplied c (.idx name i) ↔ name ∈ c.arrs.map Prod.fst ∧ Supplied c i := by
  simp [Supplied, check]

@[simp] theorem supplied_amp (c : Ctx) (name : String) (i : SExpr) :
    Supplied c (.amp name i) ↔ name ∈ c.amps.map Prod.fst ∧ Supplied c i := by
  simp [Supplied, check]

/-- A defined function may conceal missing arrays or exhaust fuel; either requires a future
successful-evaluation certificate rather than the existing numerical default to zero. -/
@[simp] theorem function_rejected (c : Ctx) (name : String) (args : List SExpr) :
    ¬ Supplied c (.app name args) := by simp [Supplied, check]

@[simp] theorem function_family_rejected (c : Ctx) (name : String)
    (args : List SExpr) (x : SExpr) : ¬ Supplied c (.appFun name args x) := by
  simp [Supplied, check]

theorem missing_scalar_rejected (c : Ctx) (name : String)
    (h : name ∉ c.vars.map Prod.fst) : ¬ Supplied c (.var name) := by
  simpa using h

theorem missing_array_rejected (c : Ctx) (name : String) (i : SExpr)
    (h : name ∉ c.arrs.map Prod.fst) : ¬ Supplied c (.idx name i) := by
  simp [h]

/-- Direct real arithmetic remains accepted, independently of definition fuel. -/
example : Supplied ({} : Ctx) (.div (.lit 1) (.lit 2)) := rfl

/-- A sum supplies its binder to its body. -/
example : Supplied ({} : Ctx) (.sum "i" (.lit 4) (.var "i")) := rfl

/-- The same binder does not supply its own upper bound. -/
example : ¬ Supplied ({} : Ctx) (.sum "i" (.var "i") (.var "i")) := by decide

/-- A supplied array does not excuse an unbound array index. -/
example : ¬ Supplied ({ arrs := [("synthEps", fun _ => 0)] } : Ctx)
    (.idx "synthEps" (.var "missing")) := by decide

/-- The actual emitted ladder bound is accepted with explicit scalar and array bindings. -/
example (n j : ℂ) (eps : Nat → ℂ) :
    Supplied ({ vars := [("n", n), ("j", j)], arrs := [("synthEps", eps)] } : Ctx)
      (.mul (.var "n") (.idx "synthEps" (.add (.var "j") (.lit 1)))) := rfl

end FormalRV.QParamSpecPPM.ErrorInputs
