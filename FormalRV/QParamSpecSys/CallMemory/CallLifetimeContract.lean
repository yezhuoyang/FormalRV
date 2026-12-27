import FormalRV.QParamSpecSys.Execution.LifetimeFraming
import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec
import FormalRV.QParamSpecSys.Core.StableSort

/-!
# Local qubit budgets and returned leases of a call

This module defines the call lifetime `Certificate`: local qubit budgets and returned leases, using the
canonical physical allocation ledger. `ordered`, `borrowed`, `returnCount`, `retained` and
`preservesInputs` are its ingredients, and `certifyFromRun` and `certify` produce it
(`certifyFromRun_eq`, `certify_eq`). Its consequences are `Certificate.prefix_bound`,
`Certificate.framed`, `Certificate.returned_ready`, `Certificate.borrowed_present` and
`Certificate.no_borrowed_release`.
-/
namespace FormalRV.QParamSpecSys.CallLifetimeContract
open FormalRV.System.SysProg Lifetimes AuthoredResourceSpec
set_option autoImplicit false

def ordered (env : String → Nat) (ops : List SysOp) : List SysOp :=
  StableSort.byTime (fun op ↦ op.startAt.toNs env) ops

theorem ordered_perm (env : String → Nat) (ops : List SysOp) :
    (ordered env ops).Perm ops := by
  rw [ordered, StableSort.byTime_eq]
  exact List.perm_insertionSort _ _

/-- Inputs are the identities used before their first local allocation, including workspace. -/
def borrowed (env : String → Nat) (ops : List SysOp) : List Key :=
  ((ops.foldl (fun (state : List Key × List Key) op ↦
    (state.1 ++ LifetimeFrame.opened env op,
      state.2 ++ (usedKeys env op ++ releasedKeys env op).filter
        (fun key ↦ !state.1.contains key))) ([], [])).2).eraseDups

def returnCount (fields : List (String × Nat)) (name : String) : Option Nat :=
  match fields.filter (fun entry ↦ entry.1 == name ++ "_returned_ancilla_qubits") with
  | [] => some 0
  | [(_, count)] => some count
  | _ => none

def retained (inputs : List Key) (ledger : Ledger) : List Lease :=
  ledger.live.filter (fun lease ↦ !inputs.contains lease.key)

def preservesInputs (env : String → Nat) (inputs : List Key) (ops : List SysOp)
    (ledger : Ledger) : Bool :=
  ops.all (fun op ↦ (releasedKeys env op).all (fun key ↦ !inputs.contains key)) &&
    inputs.all (fun key ↦ ledger.live.any (fun lease ↦ lease.key == key))

structure Certificate (timing : SysParams) (env : String → Nat)
    (fields : List (String × Nat)) (name : String) (start finish : Nat) (ops : List SysOp) where
  budget : Budget
  named : readBudget fields (name ++ "_") = some budget
  returned : Nat
  namedReturn : returnCount fields name = some returned
  ledger : Ledger
  lifetime : run timing env (ordered env ops) (initial (borrowed env (ordered env ops))) =
    some ledger
  inputsUnique : unique (borrowed env (ordered env ops)) = true
  peakBound : ledger.peak ≤ budget.qubits
  interval : start ≤ finish
  runtimeBound : finish - start ≤ budget.runtimeNs
  windows : (ordered env ops).all (fun op ↦ decide (start ≤ op.startAt.toNs env ∧
    op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish)) = true
  inputsPreserved : preservesInputs env (borrowed env (ordered env ops))
    (ordered env ops) ledger = true
  returnedCount : (retained (borrowed env (ordered env ops)) ledger).length = returned
  returnReady : ledger.live.all (fun lease ↦ decide (lease.busyUntil ≤ finish)) = true

private def checkLedger (timing : SysParams) (env : String → Nat)
    (fields : List (String × Nat)) (name : String) (start finish : Nat) (ops : List SysOp)
    (budget : Budget) (named : readBudget fields (name ++ "_") = some budget)
    (returned : Nat) (namedReturn : returnCount fields name = some returned)
    (ledger : Ledger)
    (lifetime : run timing env (ordered env ops)
      (initial (borrowed env (ordered env ops))) = some ledger) :
    Option (Certificate timing env fields name start finish ops) := do
  if inputsUnique : unique (borrowed env (ordered env ops)) then
    if peakBound : ledger.peak ≤ budget.qubits then
      if interval : start ≤ finish then
        if runtimeBound : finish - start ≤ budget.runtimeNs then
          if windows : (ordered env ops).all (fun op ↦ decide (start ≤ op.startAt.toNs env ∧
              op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish)) then
            if inputsPreserved : preservesInputs env (borrowed env (ordered env ops))
                (ordered env ops) ledger then
              if returnedCount : (retained (borrowed env (ordered env ops)) ledger).length =
                  returned then
                if returnReady : ledger.live.all (fun lease ↦ decide (lease.busyUntil ≤ finish))
                then return ⟨budget, named, returned, namedReturn, ledger, lifetime,
                  inputsUnique, peakBound, interval, runtimeBound, windows, inputsPreserved,
                  returnedCount, returnReady⟩
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

/-- Complete the same storage admission using an existing exact lifetime execution.
All named budgets, time windows, borrowed-input and return obligations are still checked. -/
def certifyFromRun (timing : SysParams) (env : String → Nat) (fields : List (String × Nat))
    (name : String) (start finish : Nat) (ops : List SysOp) (ledger : Ledger)
    (lifetime : run timing env (ordered env ops)
      (initial (borrowed env (ordered env ops))) = some ledger) :
    Option (Certificate timing env fields name start finish ops) := do
  match named : readBudget fields (name ++ "_"), namedReturn : returnCount fields name with
  | some budget, some returned =>
      checkLedger timing env fields name start finish ops budget named returned namedReturn
        ledger lifetime
  | _, _ => none

def certify (timing : SysParams) (env : String → Nat) (fields : List (String × Nat))
    (name : String) (start finish : Nat) (ops : List SysOp) :
    Option (Certificate timing env fields name start finish ops) := do
  match named : readBudget fields (name ++ "_"), namedReturn : returnCount fields name with
  | some budget, some returned =>
    match lifetime : run timing env (ordered env ops)
        (initial (borrowed env (ordered env ops))) with
    | none => none
    | some ledger =>
        checkLedger timing env fields name start finish ops budget named returned namedReturn
          ledger lifetime
  | _, _ => none

theorem certifyFromRun_eq {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops : List SysOp} {ledger : Ledger}
    (lifetime : run timing env (ordered env ops)
      (initial (borrowed env (ordered env ops))) = some ledger) :
    certifyFromRun timing env fields name start finish ops ledger lifetime =
      certify timing env fields name start finish ops := by
  unfold certifyFromRun certify
  split
  · split
    · rename_i failed
      rw [lifetime] at failed
      contradiction
    · rename_i actualLedger executed
      have sameLedger := Option.some.inj (executed.symm.trans lifetime)
      subst actualLedger
      rfl
  · rfl

/-- A stored contract is the exact successful result of canonical local storage admission. -/
theorem certify_eq {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (certificate : Certificate timing env fields name start finish ops) :
    certify timing env fields name start finish ops = some certificate := by
  rcases certificate with ⟨budget, named, returned, namedReturn, ledger, lifetime,
    inputsUnique, peakBound, interval, runtimeBound, windows, inputsPreserved,
    returnedCount, returnReady⟩
  unfold certify
  split
  · rename_i actualBudget actualReturn budgetRead returnRead
    have sameBudget := Option.some.inj (budgetRead.symm.trans named)
    have sameReturn := Option.some.inj (returnRead.symm.trans namedReturn)
    subst actualBudget actualReturn
    split
    · rename_i failed
      rw [lifetime] at failed
      contradiction
    · rename_i actualLedger executed
      have sameLedger := Option.some.inj (executed.symm.trans lifetime)
      subst actualLedger
      simp [checkLedger, inputsUnique, peakBound, interval, runtimeBound,
        inputsPreserved, returnedCount, returnReady]
      simpa only [List.all_eq_true, decide_eq_true_eq] using! windows
  · rename_i missing
    exact False.elim (missing budget returned named namedReturn)

variable {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
  {name : String} {start finish : Nat} {ops : List SysOp}

/-- One local budget bounds all execution prefixes, including idle allocated workspace. -/
theorem Certificate.prefix_bound (contract : Certificate timing env fields name start finish ops)
    {front rest : List SysOp} {middle : Ledger} (partition : ordered env ops = front ++ rest)
    (prefixRun : run timing env front (initial (borrowed env (ordered env ops))) = some middle) :
    middle.live.length ≤ contract.budget.qubits := by
  have full : run timing env (front ++ rest) (initial (borrowed env (ordered env ops))) =
      some contract.ledger := by
    rw [← partition]
    exact contract.lifetime
  exact (prefix_live_le_final_peak (initial_live_le_peak _) prefixRun full).trans contract.peakBound

/-- Reuse the local certificate with a disjoint retained caller frame and previous peak. -/
theorem Certificate.framed (contract : Certificate timing env fields name start finish ops)
    (foreign : List Lease) (disjoint : LifetimeFraming.apart env foreign (ordered env ops))
    (priorPeak : Nat) :
    ∃ result, run timing env (ordered env ops)
      (LifetimeFraming.remembering priorPeak
        (LifetimeFraming.framed foreign (initial (borrowed env (ordered env ops))))) = some result ∧
      result.live = foreign ++ contract.ledger.live ∧
      result.peak ≤ max priorPeak (foreign.length + contract.budget.qubits) :=
  LifetimeFraming.peak_bound_with_history contract.lifetime disjoint contract.peakBound priorPeak

theorem Certificate.returned_ready (contract : Certificate timing env fields name start finish ops)
    {lease : Lease} (member : lease ∈ contract.ledger.live) : lease.busyUntil ≤ finish :=
  of_decide_eq_true (List.all_eq_true.mp contract.returnReady lease member)

theorem Certificate.borrowed_present
    (contract : Certificate timing env fields name start finish ops)
    {key : Key} (member : key ∈ borrowed env (ordered env ops)) :
    ∃ lease ∈ contract.ledger.live, lease.key = key := by
  have preserved := contract.inputsPreserved
  simp only [preservesInputs, Bool.and_eq_true] at preserved
  simpa only [List.any_eq_true, beq_iff_eq] using! List.all_eq_true.mp preserved.2 key member

theorem Certificate.no_borrowed_release
    (contract : Certificate timing env fields name start finish ops)
    {op : SysOp} (member : op ∈ ordered env ops) {key : Key}
    (released : key ∈ releasedKeys env op) :
    key ∉ borrowed env (ordered env ops) := by
  have preserved := contract.inputsPreserved
  simp only [preservesInputs, Bool.and_eq_true] at preserved
  have absent := List.all_eq_true.mp (List.all_eq_true.mp preserved.1 op member) key released
  simpa using! absent

#verify_clean ordered_perm
#verify_clean certifyFromRun
#verify_clean certifyFromRun_eq
#verify_clean certify_eq
#verify_clean Certificate.prefix_bound
#verify_clean Certificate.framed
#verify_clean Certificate.returned_ready
#verify_clean Certificate.borrowed_present
#verify_clean Certificate.no_borrowed_release
end FormalRV.QParamSpecSys.CallLifetimeContract
