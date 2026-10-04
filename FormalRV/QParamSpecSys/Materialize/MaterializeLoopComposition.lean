import FormalRV.QParamSpecSys.Materialize.Materialize

/-! Bind symbolic per-trip proofs to the canonical executable source materializer.
The fuel bounds syntax nesting, independently of the number of dynamic iterations.
-/
namespace FormalRV.QParamSpecSys.Materialize
open FormalRV.System.SysProg FormalRV.QEC.Parametric
set_option autoImplicit false

theorem collect_of_trips {α : Type} (f : α → Option (List SysOp)) (body : α → List SysOp)
    (indices : List α) (trips : ∀ i ∈ indices, f i = some (body i)) :
    collect f indices = some (indices.flatMap body) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [collect, trips i (by simp), Option.bind_some, List.flatMap_cons]
    rw [ih (fun j hj ↦ trips j (by simp [hj]))]
    rfl

theorem expand_loop_of_trips (gadgets : List SysGadget) (globals locals : Bindings)
    (active : List String) (offset fuel : Nat) (binder : String)
    (lo hi : IdxExpr) (period : Time) (source : SysProg) (body : Nat → List SysOp)
    (closed : (exprClosed (locals ++ globals) lo && exprClosed (locals ++ globals) hi &&
      exprClosed (locals ++ globals) period.value) = true)
    (trips : ∀ j, j < hi.eval (envOf (locals ++ globals)) - lo.eval (envOf (locals ++ globals)) →
      expand gadgets globals fuel
        ((binder, lo.eval (envOf (locals ++ globals)) + j) :: locals) active
        (offset + j * period.toNs (envOf (locals ++ globals))) source = some (body j)) :
    expand gadgets globals (fuel + 1) locals active offset
      (.forRange binder lo hi period source) =
      some ((List.range (hi.eval (envOf (locals ++ globals)) -
        lo.eval (envOf (locals ++ globals)))).flatMap body) := by
  simp only [expand, closed, ↓reduceIte]
  exact collect_of_trips _ body _ (fun j hj ↦ trips j (List.mem_range.mp hj))

#verify_clean collect_of_trips
#verify_clean expand_loop_of_trips
end FormalRV.QParamSpecSys.Materialize
