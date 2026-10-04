import FormalRV.QParamSpecSys.CallMemory.BorrowedInputAssembly
import FormalRV.QParamSpecSys.CallLeases.LifetimePermutedInputs

/-! Assemble the canonical primitive storage contract from a saved execution whose input list
has a different order. All named budgets, windows, preserved inputs and returned leases remain
obligations. The existing local-proof constructor supplies primitive memory without another run. -/
namespace FormalRV.QParamSpecSys.PermutedPrimitiveStorage
open FormalRV.System.SysProg Lifetimes CallLifetimeContract
set_option autoImplicit false

/-- Exact returned keys imply that no private lease remains, without replaying the body. -/
theorem no_private_of_keys {inputs : List Key} {ledger : Ledger}
    (keys : ledger.live.map Lease.key = inputs) : retained inputs ledger = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro lease member
  have present : inputs.contains lease.key = true := by
    apply List.contains_iff_mem.mpr
    rw [← keys]
    exact List.mem_map_of_mem member
  simp only [present, Bool.not_true, Bool.false_eq_true, not_false_eq_true]

/-- Input preservation uses the exact release identities and the saved returned-key equation. -/
theorem preserves_of_keys {env : String → Nat} {ops : List SysOp}
    {inputs : List Key} {ledger : Ledger}
    (noRelease : (ops.flatMap (releasedKeys env)).all (fun key ↦ !inputs.contains key) = true)
    (keys : ledger.live.map Lease.key = inputs) : preservesInputs env inputs ops ledger = true := by
  simp only [preservesInputs, Bool.and_eq_true]
  constructor
  · simpa only [List.all_flatMap] using noRelease
  · apply List.all_eq_true.mpr
    intro key member
    rw [← keys] at member
    obtain ⟨lease, present, rfl⟩ := List.mem_map.mp member
    exact List.any_eq_true.mpr ⟨lease, present, beq_self_eq_true _⟩

/-- A release list containing no data identity cannot release an initial data-register input. -/
theorem data_not_released (width : Nat) (released : List Key)
    (noData : released.all (fun key ↦ decide (key.1 ≠ Reg.data)) = true) :
    released.all (fun key ↦ !(VerifiedResources.dataInputs width).contains key) = true := by
  apply List.all_eq_true.mpr
  intro key member
  have other : key.1 ≠ Reg.data := of_decide_eq_true (List.all_eq_true.mp noData key member)
  have absent : key ∉ VerifiedResources.dataInputs width := by
    intro present
    obtain ⟨index, _, same⟩ := List.mem_map.mp present
    exact other (congrArg Prod.fst same).symm
  cases present : (VerifiedResources.dataInputs width).contains key with
  | false => rfl
  | true => exact False.elim (absent (List.contains_iff_mem.mp present))

/-- Cache identities with a proved canonical equality, so assembling data does not infer them again. -/
def ofCachedRun {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    {inputs cachedInputs : List Key} {reference : Ledger}
    (executed : run timing env ops (initial inputs) = some reference)
    (events : CallMemory.events env (ops.map CallMemory.Action.primitive) =
      ops.map CallMemory.Event.primitive)
    (ports : cachedInputs.Perm inputs)
    (actualPorts : SourceServices.localInputs env ops = cachedInputs)
    (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget fields (name ++ "_") = some budget)
    (returned : Nat) (namedReturn : returnCount fields name = some returned)
    (inputsUnique : unique inputs = true)
    (peakBound : reference.peak ≤ budget.qubits)
    (interval : start ≤ finish) (runtimeBound : finish - start ≤ budget.runtimeNs)
    (windows : ops.all (fun op ↦ decide (start ≤ op.startAt.toNs env ∧
      op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish)) = true)
    (inputsPreserved : preservesInputs env inputs ops reference = true)
    (returnedCount : (retained inputs reference).length = returned)
    (returnReady : reference.live.all (fun lease ↦ decide (lease.busyUntil ≤ finish)) = true) :
    Certificate timing env fields name start finish ops := by
  let moved := LifetimePermutedInputs.transport executed ports
  have ordered_eq := BorrowedInputAssembly.canonical_order env ops events
  have uniquePorts : unique cachedInputs = true := by
    have uniqueReference : inputs.Nodup := of_decide_eq_true inputsUnique
    exact decide_eq_true (ports.nodup_iff.mpr uniqueReference)
  refine ⟨budget, named, returned, namedReturn, moved.ledger, ?_, ?_, ?_,
    interval, runtimeBound, ?_, ?_, ?_, ?_⟩
  · change run timing env (ordered env ops) (initial (SourceServices.localInputs env ops)) = _
    rw [ordered_eq, actualPorts]
    exact moved.executed
  · change unique (SourceServices.localInputs env ops) = true
    rw [actualPorts]
    exact uniquePorts
  · exact (LifetimePermutedInputs.exact_peak executed ports).le.trans peakBound
  · simpa only [ordered_eq] using windows
  · change preservesInputs env (SourceServices.localInputs env ops) (ordered env ops) _ = true
    rw [actualPorts, ordered_eq]
    exact LifetimePermutedInputs.inputs_preserved executed ports inputsPreserved
  · change (retained (SourceServices.localInputs env ops) _).length = returned
    rw [actualPorts]
    exact (congrArg List.length
      (LifetimePermutedInputs.private_returns executed ports)).trans returnedCount
  · exact LifetimePermutedInputs.readiness executed ports finish returnReady

/-- Read the exact primitive peak through the assembled contract without reducing its execution. -/
theorem ofCachedRun_peak {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    {inputs cachedInputs : List Key} {reference : Ledger}
    (executed : run timing env ops (initial inputs) = some reference)
    (events : CallMemory.events env (ops.map CallMemory.Action.primitive) =
      ops.map CallMemory.Event.primitive)
    (ports : cachedInputs.Perm inputs)
    (actualPorts : SourceServices.localInputs env ops = cachedInputs)
    (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget fields (name ++ "_") = some budget)
    (returned : Nat) (namedReturn : returnCount fields name = some returned)
    (inputsUnique : unique inputs = true)
    (peakBound : reference.peak ≤ budget.qubits)
    (interval : start ≤ finish) (runtimeBound : finish - start ≤ budget.runtimeNs)
    (windows : ops.all (fun op ↦ decide (start ≤ op.startAt.toNs env ∧
      op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish)) = true)
    (inputsPreserved : preservesInputs env inputs ops reference = true)
    (returnedCount : (retained inputs reference).length = returned)
    (returnReady : reference.live.all (fun lease ↦ decide (lease.busyUntil ≤ finish)) = true) :
    (CallContractAssembly.LocalProof.ofStorage
      (ofCachedRun executed events ports actualPorts budget named returned namedReturn inputsUnique
        peakBound interval runtimeBound windows inputsPreserved returnedCount returnReady)).memory.final.peak =
      reference.peak := LifetimePermutedInputs.exact_peak executed ports

/-- Exact input transport discharges the original storage contract, not a weaker admission. -/
def ofRun {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    {inputs : List Key} {reference : Ledger}
    (executed : run timing env ops (initial inputs) = some reference)
    (events : CallMemory.events env (ops.map CallMemory.Action.primitive) =
      ops.map CallMemory.Event.primitive)
    (ports : (SourceServices.localInputs env ops).Perm inputs)
    (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget fields (name ++ "_") = some budget)
    (returned : Nat) (namedReturn : returnCount fields name = some returned)
    (inputsUnique : unique inputs = true)
    (peakBound : reference.peak ≤ budget.qubits)
    (interval : start ≤ finish) (runtimeBound : finish - start ≤ budget.runtimeNs)
    (windows : ops.all (fun op ↦ decide (start ≤ op.startAt.toNs env ∧
      op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish)) = true)
    (inputsPreserved : preservesInputs env inputs ops reference = true)
    (returnedCount : (retained inputs reference).length = returned)
    (returnReady : reference.live.all (fun lease ↦ decide (lease.busyUntil ≤ finish)) = true) :
    Certificate timing env fields name start finish ops :=
  ofCachedRun executed events ports rfl budget named returned namedReturn inputsUnique peakBound
    interval runtimeBound windows inputsPreserved returnedCount returnReady

#verify_clean ofRun
#verify_clean ofCachedRun
#verify_clean ofCachedRun_peak
#verify_clean no_private_of_keys
#verify_clean preserves_of_keys
#verify_clean data_not_released
end FormalRV.QParamSpecSys.PermutedPrimitiveStorage
