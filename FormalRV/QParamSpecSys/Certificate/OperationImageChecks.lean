import FormalRV.QParamSpecSys.Certificate.ResourceReflection
import Mathlib.Data.List.Forall2

/-! Bounded kernel checks for instruction images. Native evaluation proposes two chunked
lists only. Both original-list equalities and every image obligation are checked by the kernel;
List.rel_append composes the proofs without reevaluating an execution or an entire trace. -/
namespace FormalRV.QParamSpecSys.OperationImageChecks
open FormalRV.System.SysProg

theorem original (relation : SysOp → SysOp → Prop) (source target left right : List SysOp)
    (sourceExact : source = left) (targetExact : target = right)
    (checked : List.Forall₂ relation left right) : List.Forall₂ relation source target := by
  rw [sourceExact, targetExact]
  exact checked

open Lean Meta Elab Tactic

register_option sys.operationImages.chunkSize : Nat := {
  defValue := 32
  descr := "maximum number of instruction pairs in one kernel image check"
}

register_option sys.operationImages.progressFile : String := {
  defValue := ""
  descr := "optional progress file for bounded instruction-image checking"
}

private def data (value : Expr) : MetaM Expr := do
  mkAuxDefinitionFor (← mkAuxDeclName `operation_image_data) value (compile := false)

private def proof (type value : Expr) : MetaM Expr :=
  mkAuxTheorem type value (kind? := some `operation_image_check)

private def append (left right : Expr) : Expr :=
  mkApp3 (mkConst ``List.append [levelZero]) (mkConst ``SysOp) left right

private def proposition (relation left right : Expr) : Expr :=
  mkApp5 (mkConst ``List.Forall₂ [levelZero, levelZero])
    (mkConst ``SysOp) (mkConst ``SysOp) relation left right

elab "sys_check_operation_images" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``List.Forall₂ 5 &&
        target.getAppArgs[0]! == mkConst ``SysOp &&
        target.getAppArgs[1]! == mkConst ``SysOp do
      throwError "instruction image checks expect List.Forall₂ on two system-operation lists"
    let relation := target.getAppArgs[2]!
    let sources := target.getAppArgs[3]!
    let targets := target.getAppArgs[4]!
    let leftValues ← unsafe Meta.evalExpr (List SysOp) (toTypeExpr (List SysOp)) sources
    let rightValues ← unsafe Meta.evalExpr (List SysOp) (toTypeExpr (List SysOp)) targets
    unless leftValues.length == rightValues.length do
      throwError "instruction image lists have different lengths"
    let chunkSize := sys.operationImages.chunkSize.get (← getOptions)
    unless chunkSize > 0 do throwError "instruction image chunk size must be positive"
    let progress := sys.operationImages.progressFile.get (← getOptions)
    withOptions (Lean.Elab.async.set · false) do
      let mut parts : Array (Expr × Expr × Expr) := #[]
      let mut left := leftValues
      let mut right := rightValues
      let mut count := 0
      while !left.isEmpty do
        let checked ← Meta.withFreshCache do
          let a ← data (toExpr (left.take chunkSize))
          let b ← data (toExpr (right.take chunkSize))
          let claim := proposition relation a b
          let decision ← mkAppOptM ``decide #[some claim, none]
          let accepted ← proof (← mkEq decision (toExpr true)) (← mkEqRefl (toExpr true))
          let checked ← proof claim (← mkAppM ``of_decide_eq_true #[accepted])
          pure (a, b, checked)
        parts := parts.push checked
        count := count + (left.take chunkSize).length
        left := left.drop chunkSize
        right := right.drop chunkSize
        unless progress.isEmpty do
          IO.FS.writeFile progress s!"checked {count} instruction images\n"
      let mut a := toExpr ([] : List SysOp)
      let mut b := a
      let mut checked := mkApp3 (mkConst ``List.Forall₂.nil [levelZero, levelZero])
        (mkConst ``SysOp) (mkConst ``SysOp) relation
      for (front, back, head) in parts.reverse do
        let joined ← Meta.withFreshCache do
          let x ← data (append front a)
          let y ← data (append back b)
          let value ← mkAppM ``List.rel_append #[head, checked]
          let result ← proof (proposition relation x y) value
          pure (x, y, result)
        a := joined.1
        b := joined.2.1
        checked := joined.2.2
      unless progress.isEmpty do IO.FS.writeFile progress "checking both original lists\n"
      let sourceExact ← Meta.withFreshCache do
        proof (← mkEq sources a) (← mkEqRefl a)
      let targetExact ← Meta.withFreshCache do
        proof (← mkEq targets b) (← mkEqRefl b)
      goal.assign (mkApp8 (mkConst ``original) relation sources targets a b
        sourceExact targetExact checked)
      replaceMainGoal []

#verify_clean original
end FormalRV.QParamSpecSys.OperationImageChecks
