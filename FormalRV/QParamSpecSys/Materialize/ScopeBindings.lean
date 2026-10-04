import FormalRV.QParamSpecSys.Materialize.ParameterScope

/-! Extend a checked scalar scope without fixing its values or the caller's extra bindings.
These rules use the materializer's first-binding lookup, including lexical shadowing. -/
namespace FormalRV.QParamSpecSys.ScopeBindings
open Materialize ParameterScope
set_option autoImplicit false

theorem value_here (bindings : Bindings) (name : String) (value : Nat) :
    envOf ((name, value) :: bindings) name = value := by simp [envOf]

theorem value_other (bindings : Bindings) (name other : String) (value : Nat)
    (different : name ≠ other) :
    envOf ((name, value) :: bindings) other = envOf bindings other := by
  simp [envOf, different]

theorem push {scope : List String} {bindings : Bindings}
    (supplied : Supplies scope bindings) (name : String) (value : Nat) :
    Supplies (name :: scope) ((name, value) :: bindings) := by
  intro other known
  by_cases same : name = other
  · subst other
    simp [bound]
  · simp only [names, List.map_cons, bound, List.find?_cons, same, beq_eq_false_iff_ne.mpr same,
      Bool.false_eq_true, if_false] at known ⊢
    exact supplied other known

#verify_clean value_here
#verify_clean value_other
#verify_clean push
end FormalRV.QParamSpecSys.ScopeBindings
