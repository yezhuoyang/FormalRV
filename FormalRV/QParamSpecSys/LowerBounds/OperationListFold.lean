import FormalRV.QParamSpecSys.Certificate.OperationListChecks
import FormalRV.QParamSpecSys.LowerBounds.ServiceWorkTransport
import FormalRV.QParamSpecSys.Certificate.TextResourceAudit

/-! Bounded kernel proofs of canonical numerical observations on reflected instruction lists.
Candidate numerals may be supplied or computed. Kernel-checked equalities, an abstract append
rule and exact list transport establish the result without a whole-trace reduction. -/
namespace FormalRV.QParamSpecSys.OperationListFold
open FormalRV.System.SysProg
set_option autoImplicit false

structure Rule where
  measure : List SysOp → Nat
  combine : Nat → Nat → Nat
  append : ∀ first rest, measure (first ++ rest) = combine (measure first) (measure rest)

def workRule (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : MachineContract.Axis) : Rule where
  measure := ProgramResourceBounds.work timing env factories axis
  combine := Nat.add
  append := ServiceWorkTransport.append timing env factories axis

theorem completion_append (timing : SysParams) (env : String → Nat)
    (first rest : List SysOp) :
    TextResourceAudit.completionNs timing env (first ++ rest) =
      max (TextResourceAudit.completionNs timing env first)
        (TextResourceAudit.completionNs timing env rest) := by
  induction first with
  | nil => simp [TextResourceAudit.completionNs]
  | cons op first ih => simp [TextResourceAudit.completionNs, ih, max_assoc]

def completionRule (timing : SysParams) (env : String → Nat) : Rule where
  measure := TextResourceAudit.completionNs timing env
  combine := max
  append := completion_append timing env

theorem checked_append (rule : Rule) (first rest : List SysOp) (left right result : Nat)
    (head : rule.measure first = left) (tail : rule.measure rest = right)
    (joined : rule.combine left right = result) : rule.measure (first ++ rest) = result := by
  rw [rule.append, head, tail, joined]

theorem checked_equal (rule : Rule) (original pieces : List SysOp) (result : Nat)
    (same : original = pieces) (checked : rule.measure pieces = result) :
    rule.measure original = result := by
  rw [same]
  exact checked

open Lean Meta Elab Tactic

register_option sys.operationFold.progressFile : String := {
  defValue := ""
  descr := "optional progress file for bounded numerical instruction-list proofs"
}

private def saveProof (type value : Expr) : MetaM Expr :=
  mkAuxTheorem type value (kind? := some `operation_fold_check)

private def appendParts? (expression : Expr) : Option (Expr × Expr) :=
  if expression.isAppOfArity ``List.append 3 then
    some (expression.getAppArgs[1]!, expression.getAppArgs[2]!)
  else none

private def calculate (expression : Expr) (candidate : Nat) : MetaM (Expr × Expr) := do
  let numeral := toExpr candidate
  let proof ← saveProof (← mkEq expression numeral) (← mkEqRefl numeral)
  return (numeral, proof)

private def foldOperations (input : Syntax) (supplied : Option Syntax) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Eq 3 && target.getAppArgs[0]! == mkConst ``Nat do
      throwError "operation folds expect an equality of natural numbers"
    let lhs := target.getAppArgs[1]!
    unless lhs.isApp do throwError "operation folds expect a measure applied to instructions"
    let operations := lhs.appArg!
    unless ← isDefEq (← inferType operations) (toTypeExpr (List SysOp)) do
      throwError "operation folds expect instructions as the final measure argument"
    let rule ← Elab.Term.elabTermEnsuringType input (mkConst ``Rule)
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let rule ← instantiateMVars rule
    let progressPath := sys.operationFold.progressFile.get (← getOptions)
    unless progressPath.isEmpty do IO.FS.writeFile progressPath "matching the abstract measure\n"
    -- Compare functions before applying them to the large list. Comparing their values
    -- here can unfold the entire fold merely to discover that the functions agree.
    let measure ← whnf (mkApp (mkConst ``Rule.measure) rule)
    unless ← isDefEq measure lhs.appFn! do
      throwError "operation fold rule does not match the requested measure"
    let rule ← instantiateMVars rule
    let measure ← instantiateMVars measure
    let candidateValues : Option (List Nat) ← match supplied with
      | none => pure none
      | some authored => do
        let data ← Elab.Term.elabTermEnsuringType authored (toTypeExpr (List Nat))
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        let data ← instantiateMVars data
        let values ← unsafe Meta.evalExpr (List Nat) (toTypeExpr (List Nat)) data
        pure (some values)
    let expression ← match operations with
      | .const name [] => pure (← getConstInfoDefn name).value
      | _ => pure operations
    withOptions (Lean.Elab.async.set · false) do
      let mut tasks : List (Expr × Bool) := [(expression, false)]
      let mut results : List (Expr × Expr × Expr × Expr) := []
      let mut processed : Nat := 0
      let mut pending := candidateValues.getD []
      unless progressPath.isEmpty do IO.FS.writeFile progressPath "starting bounded calculations\n"
      while !tasks.isEmpty do
        let (piece, joined) :: todo := tasks
          | throwError "operation folds lost the next list piece"
        tasks := todo
        match appendParts? piece with
        | some (first, rest) =>
          if joined then
            let (restData, right, tail, restEq) :: (firstData, left, head, firstEq) :: remaining :=
                results | throwError "operation folds lost a checked child"
            let checked ← Meta.withFreshCache do
              let value := mkApp3 (mkConst ``List.append [levelZero])
                (mkConst ``SysOp) firstData restData
              let data ← mkAuxDefinitionFor (← mkAuxDeclName `operation_fold_data) value
                (compile := false)
              let combination := mkApp3 (mkConst ``Rule.combine) rule left right
              let reduced ← withTransparency .all <| reduce combination
              let some combined ← (Meta.evalNat reduced).run
                | throwError "operation fold combination did not reduce to a natural number"
              let (number, addition) ← calculate combination combined
              let proof ← saveProof (← mkEq (mkApp measure data) number)
                (mkAppN (mkConst ``checked_append)
                  #[rule, firstData, restData, left, right, number, head, tail, addition])
              let same ← saveProof (← mkEq piece data)
                (mkApp6 (mkConst ``OperationListChecks.append_equal)
                  first rest firstData restData firstEq restEq)
              pure (data, number, proof, same)
            results := checked :: remaining
          else
            tasks := (first, false) :: (rest, false) :: (piece, true) :: tasks
        | none =>
          if processed == 0 && !progressPath.isEmpty then
            IO.FS.writeFile progressPath "checking first local calculation\n"
          let value ← if candidateValues.isSome then do
              let next :: rest := pending | throwError "operation fold candidates are missing"
              pending := rest
              pure next
            else unsafe Meta.evalExpr Nat (mkConst ``Nat) (mkApp measure piece)
          let (number, proof) ← Meta.withFreshCache <| calculate (mkApp measure piece) value
          results := (piece, number, proof, ← mkEqRefl piece) :: results
        processed := processed + 1
        if processed % 128 == 0 && !progressPath.isEmpty then
          IO.FS.writeFile progressPath s!"processed {processed} assembly nodes\n"
      let [(data, number, proof, partition)] := results
        | throwError "operation folds did not produce one complete proof"
      unless pending.isEmpty do throwError "operation fold candidates have unused entries"
      unless progressPath.isEmpty do
        IO.FS.writeFile progressPath "checking the complete original list\n"
      let exactPartition ← Meta.withFreshCache do
        saveProof (← mkEq operations data) partition
      -- The requested final numeral is checked too; candidate reduction supplies no axiom.
      let result := mkAppN (mkConst ``checked_equal)
        #[rule, operations, data, number, exactPartition, proof]
      let checked ← Meta.withFreshCache <| saveProof target result
      goal.assign checked
      replaceMainGoal []

elab "sys_fold_operations" " using " input:term : tactic => foldOperations input none

elab "sys_fold_operations" " using " input:term " candidates " values:term : tactic =>
  foldOperations input (some values)

#verify_clean workRule
#verify_clean completion_append
#verify_clean completionRule
#verify_clean checked_append
#verify_clean checked_equal
end FormalRV.QParamSpecSys.OperationListFold
