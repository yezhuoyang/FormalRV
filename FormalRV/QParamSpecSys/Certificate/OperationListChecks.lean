import FormalRV.QParamSpecSys.Certificate.ResourceReflection

/-!
# Kernel checks of instruction-local obligations

This module defines the tactic `sys_check_operations`, which checks instruction-local Boolean
obligations in the reflected list chunks. Each chunk is checked synchronously by the kernel, and the
final proof uses `List.all_append` (`checked_append`, `append_equal`, `checked_equal`); no native
Boolean result, list reordering or unchecked equality is used as a proof.
-/
namespace FormalRV.QParamSpecSys.OperationListChecks
open FormalRV.System.SysProg

theorem checked_append (predicate : SysOp → Bool) (first rest : List SysOp)
    (head : first.all predicate = true) (tail : rest.all predicate = true) :
    (first ++ rest).all predicate = true := by
  rw [List.all_append, head, tail]
  rfl

theorem append_equal (first rest left right : List SysOp)
    (head : first = left) (tail : rest = right) : first ++ rest = left ++ right := by
  rw [head, tail]

theorem checked_equal (predicate : SysOp → Bool) (original pieces : List SysOp)
    (same : original = pieces) (checked : pieces.all predicate = true) :
    original.all predicate = true := by
  rw [same]
  exact checked

open Lean Meta Elab Tactic

register_option sys.operationChecks.progressFile : String := {
  defValue := ""
  descr := "optional progress file for bounded instruction-local proof assembly"
}

private def obligation (predicate operations : Expr) : MetaM Expr :=
  mkEq (mkApp3 (mkConst ``List.all [Level.zero]) (mkConst ``SysOp) operations predicate)
    (toExpr true)

private def saveProof (type value : Expr) : MetaM Expr :=
  mkAuxTheorem type value (kind? := some `operation_list_check)

private def appendParts? (expression : Expr) : Option (Expr × Expr) :=
  if expression.isAppOfArity ``List.append 3 then
    some (expression.getAppArgs[1]!, expression.getAppArgs[2]!)
  else none

/-- `sys_check_operations` proves a check over a finite operation list, one operation at a time. -/
elab "sys_check_operations" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Eq 3 && target.getAppArgs[2]! == toExpr true do
      throwError "operation checks expect an equality to true"
    let lhs := target.getAppArgs[1]!
    unless lhs.isAppOfArity ``List.all 3 && lhs.getAppArgs[0]! == mkConst ``SysOp do
      throwError "operation checks expect List.all on system instructions"
    let operations := lhs.getAppArgs[1]!
    let predicate := lhs.getAppArgs[2]!
    let expression ← match operations with
      | .const name [] => pure (← getConstInfoDefn name).value
      | _ => pure operations
    -- An explicit postorder stack avoids recursive traversal of the append spine.
    withOptions (Lean.Elab.async.set · false) do
      let mut tasks : List (Expr × Bool) := [(expression, false)]
      let mut results : List (Expr × Expr × Expr) := []
      let mut processed : Nat := 0
      let progressPath := sys.operationChecks.progressFile.get (← getOptions)
      while !tasks.isEmpty do
        let (piece, joined) :: todo := tasks
          | throwError "operation checks lost the next list piece"
        tasks := todo
        match appendParts? piece with
        | some (first, rest) =>
          if joined then
            let (restData, tail, restEq) :: (firstData, head, firstEq) :: remaining := results
              | throwError "operation checks lost a checked child"
            let checked ← Meta.withFreshCache do
              -- Share the suffix in both data and proof types. Repeating the original
              -- append spine in each intermediate theorem would grow quadratically.
              let value := mkApp3 (mkConst ``List.append [Level.zero])
                (mkConst ``SysOp) firstData restData
              let data ← mkAuxDefinitionFor (← mkAuxDeclName `operation_list_data) value
                (compile := false)
              let proof ← saveProof (← obligation predicate data)
                (mkApp5 (mkConst ``checked_append) predicate firstData restData head tail)
              let same ← saveProof (← mkEq piece data)
                (mkApp6 (mkConst ``append_equal) first rest firstData restData firstEq restEq)
              pure (data, proof, same)
            results := checked :: remaining
          else
            tasks := (first, false) :: (rest, false) :: (piece, true) :: tasks
        | none =>
          let proof ← Meta.withFreshCache do
            saveProof (← obligation predicate piece) (← mkEqRefl (toExpr true))
          results := (piece, proof, ← mkEqRefl piece) :: results
        processed := processed + 1
        if processed % 128 == 0 && !progressPath.isEmpty then
          IO.FS.writeFile progressPath s!"processed {processed} assembly nodes\n"
      let [(data, proof, partition)] := results
        | throwError "operation checks did not produce one complete proof"
      unless progressPath.isEmpty do
        IO.FS.writeFile progressPath "checking the complete original list\n"
      -- Convert the list equality, then transport the Boolean fact explicitly. Converting
      -- `List.all` types directly can recompute the predicate on the entire original list.
      let exactPartition ← Meta.withFreshCache do
        saveProof (← mkEq operations data) partition
      goal.assign (mkApp5 (mkConst ``checked_equal) predicate operations data exactPartition proof)
      replaceMainGoal []

#verify_clean checked_append
#verify_clean append_equal
#verify_clean checked_equal
end FormalRV.QParamSpecSys.OperationListChecks
