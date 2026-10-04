import FormalRV.QParamSpecSys.Materialize.LinearMaterialize

/-! Small controls for the optimized local source check. Output order and scope are observed
directly; negative cases must fail rather than disappear from the resulting operation list. -/
namespace FormalRV.QParamSpecSys.LinearMaterialize.Tests
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

private def op (index : IdxExpr) (time : Nat) : SysOp :=
  { kind := .gate1q 0, qubits := [Site.dataAt index], startAt := ⟨.lit time, .ns⟩ }

private def callee : SysGadget :=
  { name := "leaf", formals := ["x"], span := ⟨.lit 9, .ns⟩,
    body := .seq (.op (op (.var "x") 2)) (.op (op (.var "global") 3)) }

private def observed (value : Option (List SysOp)) : Option (List (Nat × List Nat)) :=
  value.map fun ops ↦ ops.map fun item ↦
    (item.startAt.toNs (fun _ ↦ 0), item.qubits.map (fun site ↦ site.idx.eval (fun (_ : String) ↦ 0)))

theorem loop_call_order_and_scopes :
    observed (LinearMaterialize.materialize 12 [("global", 11)] [callee]
      (.forRange "global" (.lit 4) (.lit 6) ⟨.lit 20, .ns⟩
        (.call "leaf" [.var "global"] ⟨.lit 5, .ns⟩))) =
      some [(7, [4]), (8, [11]), (27, [5]), (28, [11])] := by decide +kernel

theorem failed_left_or_right_is_not_erased :
    LinearMaterialize.materialize 8 [] []
      (.seq (.op (op (.lit 0) 0)) (.op (op (.var "missing") 1))) = none ∧
    LinearMaterialize.materialize 8 [] []
      (.seq (.op (op (.var "missing") 0)) (.op (op (.lit 0) 1))) = none := by
  decide +kernel

theorem zero_trip_guard_and_fuel :
    LinearMaterialize.materialize 8 [] []
      (.forRange "i" (.lit 7) (.lit 7) ⟨.lit 2, .ns⟩ (.guard [] .skip)) = some [] ∧
    LinearMaterialize.materialize 8 [] [] (.guard [] .skip) = none ∧
    LinearMaterialize.materialize 0 [] [] .skip = none := by decide +kernel

theorem recursive_calls_are_rejected :
    LinearMaterialize.materialize 10 []
      [{ name := "again", formals := [], span := ⟨.lit 1, .ns⟩,
         body := .call "again" [] ⟨.lit 0, .ns⟩ }]
      (.call "again" [] ⟨.lit 0, .ns⟩) = none := by decide +kernel

#verify_clean loop_call_order_and_scopes
#verify_clean failed_left_or_right_is_not_erased
#verify_clean zero_trip_guard_and_fuel
#verify_clean recursive_calls_are_rejected
end FormalRV.QParamSpecSys.LinearMaterialize.Tests
