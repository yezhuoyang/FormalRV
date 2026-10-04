import FormalRV.QParamSpecSys.Materialize.MaterializeLoopComposition
import FormalRV.QParamSpecSys.Materialize.ScopeBindings

/-! Assemble source loops from one quantified body rule. The number of trips is never
evaluated by the proof. Binder values use lo+j; clock offsets use j, as in the language. -/
namespace FormalRV.QParamSpecSys.SourceLoopFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize ParameterScope
set_option autoImplicit false

theorem named (scope : List String) (name : String) :
    bound (names scope) name = true ↔ name ∈ scope := by
  induction scope with
  | nil => simp [names, bound]
  | cons first rest ih =>
    by_cases same : first = name
    · subst first; simp [names, bound]
    · simpa [names, bound, same, Ne.symm same] using ih

theorem restrict {small large : List String} {bindings : Bindings}
    (saved : Supplies large bindings) (inside : ∀ name ∈ small, name ∈ large) :
    Supplies small bindings := by
  intro name present
  exact saved name ((named large name).mpr (inside name ((named small name).mp present)))

theorem source {gadgets : List SysGadget} {globals locals : Bindings}
    {active : List String} {offset : Nat} {binder : String} {lo hi : IdxExpr}
    {period : Time} {body : SysProg} (ops : Nat → List SysOp)
    (closed : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
      exprClosed (locals ++ globals) period.value) = true)
    (one : ∀ j, j < hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals)) →
      Expands gadgets globals ((binder, lo.eval (envOf (locals ++ globals)) + j) :: locals)
        active (offset + j * period.toNs (envOf (locals ++ globals))) body (ops j)) :
    Expands gadgets globals locals active offset (.forRange binder lo hi period body)
      ((List.range (hi.eval (envOf (locals ++ globals)) -
        lo.eval (envOf (locals ++ globals)))).flatMap ops) := by
  apply Expands.loop closed
  have trips (indices : List Nat)
      (legal : ∀ j ∈ indices, j < hi.eval (envOf (locals ++ globals)) -
        lo.eval (envOf (locals ++ globals))) :
      Trips gadgets globals locals active offset binder (lo.eval (envOf (locals ++ globals)))
        (period.toNs (envOf (locals ++ globals))) body indices (indices.flatMap ops) := by
    induction indices with
    | nil => exact .nil
    | cons j rest ih =>
      exact .cons (one j (legal j List.mem_cons_self))
        (ih (fun k member ↦ legal k (List.mem_cons_of_mem _ member)))
  exact trips _ (fun _ member ↦ List.mem_range.mp member)

#verify_clean named
#verify_clean restrict
#verify_clean source
end FormalRV.QParamSpecSys.SourceLoopFamily
