import FormalRV.QParamSpecSys.SourceAssembly.SourceActionProjection

/-! Optional source slots reduce without inspecting their child body. The clock of a
present child is unchanged; a skipped slot does not compact later siblings. -/
namespace FormalRV.QParamSpecSys.SourceOptionalProjection
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

theorem zero_or_one (globals locals : Bindings) (calls : SourceActionProjection.Calls)
    (epoch : Nat) (binder : String) (count : IdxExpr) (period : Time) (body : SysProg)
    (test : Prop) [Decidable test]
    (counted : count.eval (envOf (locals ++ globals)) = if test then 0 else 1) :
    SourceActionProjection.actions globals calls locals epoch
      (.forRange binder (.lit 0) count period body) = if test then [] else
        SourceActionProjection.actions globals calls ((binder, 0) :: locals) epoch body := by
  simp only [SourceActionProjection.actions, nexpr_eval, Nat.sub_zero, Nat.zero_add]
  rw [counted]
  by_cases condition : test <;> simp only [condition, if_true, if_false, List.range_succ,
    List.range_zero, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
    Nat.zero_mul, Nat.add_zero]

#verify_clean zero_or_one
end FormalRV.QParamSpecSys.SourceOptionalProjection
