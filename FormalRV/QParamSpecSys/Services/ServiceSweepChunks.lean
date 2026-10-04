import FormalRV.QParamSpecSys.Certificate.OperationListChecks
import FormalRV.QParamSpecSys.Services.ServiceSweep
import FormalRV.QParamSpecSys.Services.ServiceSweepAssembly

/-! Compose bounded checks of the existing service sweep in chronological instruction order.
The state helper records only the sweep cursor; every capacity check still uses `ServiceSweep.run`.
Exact list transport retains the original instruction occurrences and their canonical weights. -/
namespace FormalRV.QParamSpecSys.ServiceSweepChunks
open FormalRV.System.SysProg ServiceSweep
set_option autoImplicit false

abbrev Cursor := Nat × List Holding

def finish : List Claim → Cursor → Cursor
  | [], cursor => cursor
  | claim :: rest, cursor => finish rest (claim.start, advance cursor.2 claim)

theorem finish_append (first rest : List Claim) (cursor : Cursor) :
    finish (first ++ rest) cursor = finish rest (finish first cursor) := by
  induction first generalizing cursor with
  | nil => rfl
  | cons claim first ih => exact ih _

theorem run_continue (capacity : Nat) (first rest : List Claim) (cursor : Cursor)
    (accepted : run capacity first cursor.1 cursor.2 = true) :
    run capacity (first ++ rest) cursor.1 cursor.2 =
      run capacity rest (finish first cursor).1 (finish first cursor).2 := by
  induction first generalizing cursor with
  | nil => rfl
  | cons claim first ih =>
    simp only [run, Bool.and_eq_true] at accepted
    simp only [List.cons_append, run, finish, accepted.1.1, accepted.1.2, Bool.true_and]
    exact ih (claim.start, advance cursor.2 claim) accepted.2

def claims (timing : SysParams) (env : String → Nat) (weight : SysOp → Nat)
    (ops : List SysOp) : List Claim :=
  nonzero (ServiceSweep.windows weight (MachineContract.traceWindows timing env ops))

theorem claims_append (timing : SysParams) (env : String → Nat) (weight : SysOp → Nat)
    (first rest : List SysOp) : claims timing env weight (first ++ rest) =
      claims timing env weight first ++ claims timing env weight rest := by
  simp only [claims, nonzero, ServiceSweep.windows, MachineContract.traceWindows,
    List.map_append, List.filter_append]

theorem checked_append (timing : SysParams) (env : String → Nat) (weight : SysOp → Nat)
    (capacity : Nat) (first rest : List SysOp) (before middle after : Cursor)
    (head : run capacity (claims timing env weight first) before.1 before.2 = true)
    (step : finish (claims timing env weight first) before = middle)
    (tail : run capacity (claims timing env weight rest) middle.1 middle.2 = true)
    (next : finish (claims timing env weight rest) middle = after) :
    run capacity (claims timing env weight (first ++ rest)) before.1 before.2 = true ∧
      finish (claims timing env weight (first ++ rest)) before = after := by
  rw [claims_append]
  constructor
  · rw [run_continue _ _ _ _ head, step]
    exact tail
  · rw [finish_append, step, next]

theorem checked_equal (timing : SysParams) (env : String → Nat) (weight : SysOp → Nat)
    (capacity : Nat) (original pieces : List SysOp) (cursor : Cursor)
    (same : original = pieces)
    (checked : run capacity (claims timing env weight pieces) cursor.1 cursor.2 = true) :
    run capacity (claims timing env weight original) cursor.1 cursor.2 = true := by
  rw [same]
  exact checked

theorem checked_claims (capacity : Nat) (source concrete : List Claim) (before after : Cursor)
    (same : source = concrete)
    (checked : run capacity concrete before.1 before.2 = true)
    (advanced : finish concrete before = after) :
    run capacity source before.1 before.2 = true ∧ finish source before = after := by
  rw [same]
  exact ⟨checked, advanced⟩

theorem all_times (timing : SysParams) (env : String → Nat) (weight : SysOp → Nat)
    (capacity : Nat) (ops : List SysOp)
    (checked : run capacity (claims timing env weight ops) 0 [] = true) (time : Nat) :
    Laws.loadAt weight (MachineContract.traceWindows timing env ops) time ≤ capacity := by
  have bounded := run_sound capacity _ 0 [] checked time (Nat.zero_le time)
  simpa only [activeLoad, List.map_nil, List.sum_nil, Nat.zero_add, claims, nonzero_load,
    windows_load] using bounded

open Lean Meta Elab Tactic

register_option sys.serviceChunks.progressFile : String := {
  defValue := ""
  descr := "optional progress file for bounded canonical service-sweep checks"
}

private def saveProof (type value : Expr) : MetaM Expr :=
  mkAuxTheorem type value (kind? := some `service_chunk_check)

private def appendParts? (expression : Expr) : Option (Expr × Expr) :=
  if expression.isAppOfArity ``List.append 3 then
    some (expression.getAppArgs[1]!, expression.getAppArgs[2]!)
  else none

private structure Segment where
  data : Expr
  before : Expr
  after : Expr
  checked : Expr
  finished : Expr
  same : Expr

private def checkOperations (supplied profileInput : Option Syntax)
    (profilePath : Option String := none) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Eq 3 && target.getAppArgs[2]! == toExpr true do
      throwError "service chunks expect a sweep equality to true"
    let lhs := target.getAppArgs[1]!
    unless lhs.isAppOfArity ``ServiceSweep.run 4 do
      throwError "service chunks expect the canonical ServiceSweep.run"
    let args := lhs.getAppArgs
    let capacity := args[0]!
    let allClaims := args[1]!
    unless allClaims.isAppOfArity ``claims 4 do
      throwError "service chunks expect ServiceSweepChunks.claims of the original instructions"
    let timing := allClaims.getAppArgs[0]!
    let env := allClaims.getAppArgs[1]!
    let weight := allClaims.getAppArgs[2]!
    let operations := allClaims.getAppArgs[3]!
    let candidateValues : Option (List Cursor) ← match supplied with
      | none => pure none
      | some authored => do
        let data ← Elab.Term.elabTermEnsuringType authored (toTypeExpr (List Cursor))
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        let data ← instantiateMVars data
        let values ← unsafe Meta.evalExpr (List Cursor) (toTypeExpr (List Cursor)) data
        pure (some values)
    let profileValues : Option (List (List Claim)) ← if let some path := profilePath then do
        let .ok json := Json.parse (← IO.FS.readFile path)
          | throwError "service profile candidate file is not valid JSON"
        let .ok encoded := (fromJson? json : Except String (List (List (List Nat))))
          | throwError "service profile candidates must be lists of natural-number triples"
        let values ← encoded.mapM fun chunk => chunk.mapM fun triple =>
          match triple with
          | [start, finish, amount] => pure (Claim.mk start finish amount)
          | _ => throwError "a service profile candidate does not have three fields"
        pure (some values)
      else match profileInput with
        | none => pure none
        | some authored => do
          let type := toTypeExpr (List (List Claim))
          let data ← Elab.Term.elabTermEnsuringType authored type
          Elab.Term.synthesizeSyntheticMVarsNoPostponing
          let data ← instantiateMVars data
          let values ← unsafe Meta.evalExpr (List (List Claim)) type data
          pure (some values)
    let makeClaims := mkApp3 (mkConst ``claims) timing env weight
    let start ← mkAppM ``Prod.mk #[args[2]!, args[3]!]
    let expression ← match operations with
      | .const name [] => pure (← getConstInfoDefn name).value
      | _ => pure operations
    let runExpr := fun data cursor => mkApp4 (mkConst ``ServiceSweep.run) capacity
      (mkApp makeClaims data) (mkProj ``Prod 0 cursor) (mkProj ``Prod 1 cursor)
    let finishExpr := fun data cursor => mkApp2 (mkConst ``finish) (mkApp makeClaims data) cursor
    withOptions (Lean.Elab.async.set · false) do
      let mut tasks : List (Expr × Bool) := [(expression, false)]
      let mut results : List Segment := []
      let mut cursor := start
      let mut processed : Nat := 0
      let mut pending := candidateValues.getD []
      let mut profiles := profileValues.getD []
      let progressPath := sys.serviceChunks.progressFile.get (← getOptions)
      while !tasks.isEmpty do
        let (piece, joined) :: todo := tasks
          | throwError "service chunks lost the next list piece"
        tasks := todo
        match appendParts? piece with
        | some (first, rest) =>
          if joined then
            let tail :: head :: remaining := results
              | throwError "service chunks lost a checked child"
            let checked ← Meta.withFreshCache do
              let value := mkApp3 (mkConst ``List.append [levelZero])
                (mkConst ``SysOp) head.data tail.data
              let data ← mkAuxDefinitionFor (← mkAuxDeclName `service_chunk_data) value
                (compile := false)
              let bundle := mkAppN (mkConst ``checked_append)
                #[timing, env, weight, capacity, head.data, tail.data,
                  head.before, head.after, tail.after, head.checked, head.finished,
                  tail.checked, tail.finished]
              let proof ← saveProof (← mkEq (runExpr data head.before) (toExpr true))
                (← mkAppM ``And.left #[bundle])
              let finished ← saveProof (← mkEq (finishExpr data head.before) tail.after)
                (← mkAppM ``And.right #[bundle])
              let same ← saveProof (← mkEq piece data)
                (mkApp6 (mkConst ``OperationListChecks.append_equal)
                  first rest head.data tail.data head.same tail.same)
              pure (Segment.mk data head.before tail.after proof finished same)
            results := checked :: remaining
          else
            tasks := (first, false) :: (rest, false) :: (piece, true) :: tasks
        | none =>
          let concrete ← if profileValues.isSome then do
              let next :: rest := profiles | throwError "service profile candidates are missing"
              profiles := rest
              mkAuxDefinitionFor (← mkAuxDeclName `service_profile_data) (toExpr next)
                (compile := false)
            else pure (mkApp makeClaims piece)
          let after ← if candidateValues.isSome then do
              let next :: rest := pending | throwError "service cursor candidates are missing"
              pending := rest
              pure (toExpr next)
            else withTransparency .all <| reduce (mkApp2 (mkConst ``finish) concrete cursor)
          let next ← Meta.withFreshCache do
            let same ← saveProof (← mkEq (mkApp makeClaims piece) concrete) (← mkEqRefl concrete)
            let run := mkApp4 (mkConst ``ServiceSweep.run) capacity concrete
              (mkProj ``Prod 0 cursor) (mkProj ``Prod 1 cursor)
            let proof ← saveProof (← mkEq run (toExpr true))
              (← mkEqRefl (toExpr true))
            let next := mkApp2 (mkConst ``finish) concrete cursor
            let finished ← saveProof (← mkEq next after) (← mkEqRefl after)
            let bundle := mkAppN (mkConst ``checked_claims)
              #[capacity, mkApp makeClaims piece, concrete, cursor, after, same, proof, finished]
            let proof ← saveProof (← mkEq (runExpr piece cursor) (toExpr true))
              (← mkAppM ``And.left #[bundle])
            let finished ← saveProof (← mkEq (finishExpr piece cursor) after)
              (← mkAppM ``And.right #[bundle])
            pure (Segment.mk piece cursor after proof finished (← mkEqRefl piece))
          cursor := next.after
          results := next :: results
        processed := processed + 1
        if processed % 128 == 0 && !progressPath.isEmpty then
          IO.FS.writeFile progressPath s!"processed {processed} assembly nodes\n"
      let [result] := results
        | throwError "service chunks did not produce one complete proof"
      unless pending.isEmpty do throwError "service cursor candidates have unused entries"
      unless profiles.isEmpty do throwError "service profile candidates have unused entries"
      unless progressPath.isEmpty do
        IO.FS.writeFile progressPath "checking the complete original list\n"
      let exactPartition ← Meta.withFreshCache do
        saveProof (← mkEq operations result.data) result.same
      let proof := mkAppN (mkConst ``checked_equal)
        #[timing, env, weight, capacity, operations, result.data, start,
          exactPartition, result.checked]
      let checked ← Meta.withFreshCache <| saveProof target proof
      goal.assign checked
      replaceMainGoal []

elab "sys_check_service_operations" : tactic => checkOperations none none

elab "sys_check_service_operations" " candidates " values:term : tactic =>
  checkOperations (some values) none

elab "sys_check_service_operations" " candidates " values:term
    " with_profiles " profiles:term : tactic => checkOperations (some values) (some profiles)

elab "sys_check_service_operations" " candidates " values:term
    " with_profiles_from " path:str : tactic =>
  checkOperations (some values) none (some path.getString)

#verify_clean finish_append
#verify_clean run_continue
#verify_clean claims_append
#verify_clean checked_append
#verify_clean checked_equal
#verify_clean checked_claims
#verify_clean all_times
end FormalRV.QParamSpecSys.ServiceSweepChunks
