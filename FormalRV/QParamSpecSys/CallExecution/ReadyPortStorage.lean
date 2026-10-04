import FormalRV.QParamSpecSys.CallMemory.BorrowedExecution
import FormalRV.QParamSpecSys.CallMemory.CallLifetimeContract
import FormalRV.QParamSpecSys.CallMemory.CallMemory

/-! Seal a fresh-output gadget from its saved physical execution and ready ports.
No interpreter or borrowed-input scanner is evaluated. The result is the existing
canonical storage certificate, including its authored budget and return count. -/
namespace FormalRV.QParamSpecSys.ReadyPortStorage
open FormalRV.System.SysProg Lifetimes CallLifetimeContract
set_option autoImplicit false

/-- Reindex a saved certificate through a proved input equation. Doing this
abstractly avoids unfolding the large actual event list in structure elaboration. -/
def memoryInputs {timing : SysParams} {env : String → Nat} {actions : List CallMemory.Action}
    {inputs : List Key} (saved : CallMemory.Certificate timing env actions inputs)
    (target : List Key) (same : target = inputs) :
    CallMemory.Certificate timing env actions target where
  final := saved.final
  executed := by cases same; exact saved.executed
  uniqueInputs := by cases same; exact saved.uniqueInputs
  closed := saved.closed

/-- Canonical deduplication of an already proved SSA identity history is free
at the proof boundary: use the uniqueness theorem rather than compute the scan. -/
theorem erase_unique {α : Type} [BEq α] [LawfulBEq α] (keys : List α)
    (unique : keys.Nodup) : keys.eraseDups = keys := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    have parts := List.nodup_cons.mp unique
    have filtered : keys.filter (fun other ↦ !other == key) = keys := by
      apply List.filter_eq_self.mpr
      intro other member
      have different : other ≠ key := by
        intro same
        exact parts.1 (same ▸ member)
      simpa using different
    rw [List.eraseDups_cons, filtered, ih parts.2]

theorem no_inputs {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {ledger : Ledger} (ran : run timing env ops (initial []) = some ledger) :
    borrowed env ops = [] := by
  exact List.perm_nil.mp (BorrowedExecution.ports_of_run ran (by simp)
    (by intro key absent; cases absent))

def ofReadyRun {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops : List SysOp} {ledger : Ledger} {outputs : List Key}
    (budget : AuthoredResourceSpec.Budget)
    (named : AuthoredResourceSpec.readBudget fields (name ++ "_") = some budget)
    (returned : returnCount fields name = some outputs.length)
    (sorted : ordered env ops = ops)
    (ran : run timing env ops (initial []) = some ledger)
    (peak : ledger.peak ≤ budget.qubits)
    (interval : start ≤ finish) (duration : finish - start ≤ budget.runtimeNs)
    (windows : ∀ op ∈ ops, start ≤ op.startAt.toNs env ∧
      op.startAt.toNs env + opHoldNsAt timing env op.kind ≤ finish)
    (ports : (ledger.live.map Lease.key).Perm outputs)
    (ready : ∀ lease ∈ ledger.live, lease.busyUntil ≤ finish) :
    Certificate timing env fields name start finish ops where
  budget := budget
  named := named
  returned := outputs.length
  namedReturn := returned
  ledger := ledger
  lifetime := by rw [sorted, no_inputs ran]; exact ran
  inputsUnique := by rw [sorted, no_inputs ran]; rfl
  peakBound := peak
  interval := interval
  runtimeBound := duration
  windows := by
    rw [sorted]
    exact List.all_eq_true.mpr (fun op member ↦ decide_eq_true (windows op member))
  inputsPreserved := by simp [sorted, no_inputs ran, preservesInputs]
  returnedCount := by
    simpa only [sorted, no_inputs ran, retained, List.contains_nil, Bool.not_false,
      List.filter_true, List.length_map] using ports.length_eq
  returnReady := List.all_eq_true.mpr (fun lease member ↦ decide_eq_true (ready lease member))

#verify_clean no_inputs
#verify_clean memoryInputs
#verify_clean erase_unique
#verify_clean ofReadyRun

/-- Any admitted execution returning these ports needs space for all of them.
This does not depend on the issue times or intermediate allocation order. -/
theorem returned_floor {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} {outputs : List Key}
    (sane : before.live.length ≤ before.peak)
    (ran : run timing env ops before = some after)
    (returned : (after.live.map Lease.key).Perm outputs) : outputs.length ≤ after.peak := by
  have bound := Lifetimes.run_live_le_peak sane ran
  simpa only [← returned.length_eq, List.length_map] using bound

#verify_clean returned_floor
end FormalRV.QParamSpecSys.ReadyPortStorage
