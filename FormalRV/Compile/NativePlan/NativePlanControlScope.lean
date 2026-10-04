import FormalRV.Compile.NativePlan.NativePlanCoverage

/-! The shared scalar-scope pass protects resource expressions from newly introduced
control binders. It checks every syntax branch, including currently inactive branches.
These consequences reuse scalar expression evaluation rather than introducing another
program or resource semantics. -/
namespace FormalRV.Compile.NativePlanControlScope
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

/-- A checked loop cannot change any expression belonging to its incoming scalar scope. -/
theorem loop_preserves
    (valid : QecScalarScope.Scoped gadgets scope (.forRange binder lo hi body))
    (closed : QecScalarScope.closed scope expression = true)
    (env : String → Nat) (arrays : IdxExpr.IdxArrEnv) (value : Nat) :
    expression.eval (IndexScope.bind env binder value) arrays = expression.eval env arrays := by
  cases valid with
  | loop fresh _ _ =>
    apply QecScalarScope.eval_congr closed
    intro name member
    have different : name ≠ binder := by
      intro equal
      subst name
      have present : scope.contains binder = true := List.contains_iff_mem.mpr member
      simp only [fresh, Bool.false_eq_true] at present
    simp [IndexScope.bind, different]

/-- Both outer endpoints keep their values on entry to an accepted loop. -/
theorem loop_bounds
    (valid : QecScalarScope.Scoped gadgets scope (.forRange binder lo hi body))
    (env : String → Nat) (arrays : IdxExpr.IdxArrEnv) (value : Nat) :
    lo.eval (IndexScope.bind env binder value) arrays = lo.eval env arrays ∧
      hi.eval (IndexScope.bind env binder value) arrays = hi.eval env arrays := by
  have closed : QecScalarScope.expressions scope [lo, hi] = true := by
    cases valid with | loop _ bounds _ => exact bounds
  simp only [QecScalarScope.expressions, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at closed
  exact ⟨loop_preserves valid closed.1 env arrays value,
    loop_preserves valid closed.2 env arrays value⟩

#verify_clean loop_preserves
#verify_clean loop_bounds
end FormalRV.Compile.NativePlanControlScope
