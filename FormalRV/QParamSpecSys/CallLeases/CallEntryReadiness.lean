import FormalRV.QParamSpecSys.CallLeases.CallMemoryReturn
import FormalRV.QParamSpecSys.Execution.LifetimeReadiness

/-!
# Callee readiness from owned input leases

A callee proves its body once; a caller supplies only owned, ready input leases and history. This module
adds the readiness lemmas `Certificate.starts_after_entry`, `Certificate.run_ready` and
`Certificate.ready_prefix` to `CallLifetimeContract`, and in `CallEntryReadiness` proves
`entry_borrowed_ready`, `entry_physical_ready` and `entry_shape` and defines `initialSnapshot` and
`enter`.
-/
namespace FormalRV.QParamSpecSys.CallLifetimeContract
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

/-- Discharge the entry-time condition from the certified callee's own windows. -/
theorem Certificate.starts_after_entry {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (certificate : Certificate timing env fields name start finish ops) :
    ∀ op ∈ ordered env ops, start ≤ op.startAt.toNs env := by
  intro op member
  have window := List.all_eq_true.mp certificate.windows op member
  exact (of_decide_eq_true window).1

/-- Construct real execution from the local proof, preserving the caller's historical peak. -/
theorem Certificate.run_ready {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (certificate : Certificate timing env fields name start finish ops) (actual : Ledger)
    (keys : actual.live.map Lease.key = borrowed env (ordered env ops))
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ start)
    (clock : actual.lastStart ≤ start) (sane : actual.live.length ≤ actual.peak) :
    ∃ result, run timing env (ordered env ops) actual = some result ∧
      LifetimeReadiness.normalize start result = LifetimeReadiness.normalize start
        (LifetimeFraming.remembering actual.peak certificate.ledger) ∧
      result.peak = max actual.peak certificate.ledger.peak ∧
      result.peak ≤ max actual.peak certificate.budget.qubits := by
  have peak : (borrowed env (ordered env ops)).length ≤ actual.peak := by
    rw [← keys, List.length_map]
    exact sane
  obtain ⟨result, ran, same, history, _⟩ := LifetimeReadiness.run_on_ready_inputs
    certificate.lifetime certificate.starts_after_entry keys ready clock peak
  refine ⟨result, ran, same, history, ?_⟩
  rw [history]
  exact max_le_max_left _ certificate.peakBound

/-- Every prefix exists and respects the callee budget plus the caller's previous maximum. -/
theorem Certificate.ready_prefix {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    (certificate : Certificate timing env fields name start finish ops) (actual : Ledger)
    (keys : actual.live.map Lease.key = borrowed env (ordered env ops))
    (ready : ∀ lease ∈ actual.live, lease.busyUntil ≤ start)
    (clock : actual.lastStart ≤ start) (sane : actual.live.length ≤ actual.peak)
    {front rest : List SysOp} (partition : ordered env ops = front ++ rest) :
    ∃ middle, run timing env front actual = some middle ∧
      middle.peak ≤ max actual.peak certificate.budget.qubits := by
  obtain ⟨result, ran, _, _, bound⟩ := certificate.run_ready actual keys ready clock sane
  rw [partition, run_append] at ran
  obtain ⟨middle, ranFront, suffix⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨middle, ranFront, (run_peak_mono suffix).trans bound⟩

#verify_clean Certificate.starts_after_entry
#verify_clean Certificate.run_ready
#verify_clean Certificate.ready_prefix
end FormalRV.QParamSpecSys.CallLifetimeContract


namespace FormalRV.QParamSpecSys.CallEntryReadiness
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

/-- An admitted opaque entry requires every borrowed key to be ready in the caller ledger. -/
theorem entry_borrowed_ready {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {id : Nat} {summary : CallMemory.Summary}
    (accepted : CallMemory.step timing env before (.enter id summary) = some after) :
    ∀ key ∈ summary.borrowed, available before.outside summary.start key = true := by
  obtain ⟨pair, changed, _⟩ := Option.bind_eq_some_iff.mp accepted
  simp only [CallMemory.transition] at changed
  split at changed
  · rename_i admitted
    have conditions := admitted
    simp only [Bool.and_eq_true] at conditions
    exact List.all_eq_true.mp conditions.1.1.2
  · contradiction

/-- Transfer actual input readiness from the accepted opaque entry, not a caller assumption. -/
theorem entry_physical_ready {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger} {id : Nat}
    {summary : CallMemory.Summary}
    (snapshot : CallMemoryReturn.ReadySnapshot before physical)
    (unique : (before.outside.live.map Lease.key).Nodup)
    (accepted : CallMemory.step timing env before (.enter id summary) = some after) :
    ∀ key ∈ summary.borrowed, available physical summary.start key = true := by
  intro key member
  exact snapshot.outside_available unique (entry_borrowed_ready accepted key member)


theorem initial_private_empty (inputs : List Key) :
    CallLifetimeContract.retained inputs (initial inputs) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro lease member
  obtain ⟨key, keyMember, equal⟩ := List.mem_map.mp member
  subst lease
  simp [keyMember]

def initialSnapshot (id : Nat) (summary : CallMemory.Summary)
    (unique : summary.borrowed.Nodup) : CallMemoryRefinement.LocalSnapshot := by
  refine ⟨id, summary, initial summary.borrowed, ?_, ?_, unique, ?_, ?_⟩
  · simp [initial_private_empty]
  · simp [initial]
  · exact initial_unique _ (decide_eq_true unique)
  · simp [initial, List.map_map, Function.comp_def]

theorem initialSnapshot_empty (id : Nat) (summary : CallMemory.Summary)
    (unique : summary.borrowed.Nodup) :
    CallMemoryReturn.privateLeases (initialSnapshot id summary unique) = [] :=
  initial_private_empty summary.borrowed

theorem available_member_ready {state : Ledger} {time : Nat} {lease : Lease}
    (unique : (state.live.map Lease.key).Nodup) (member : lease ∈ state.live)
    (ready : available state time lease.key = true) : lease.busyUntil ≤ time := by
  obtain ⟨other, otherMember, checked⟩ := List.any_eq_true.mp ready
  have facts : other.key = lease.key ∧ other.busyUntil ≤ time := by simpa using! checked
  have equal := List.inj_on_of_nodup_map unique otherMember member facts.1
  exact equal ▸ facts.2

theorem entry_shape {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {id : Nat} {summary : CallMemory.Summary}
    (accepted : CallMemory.step timing env before (.enter id summary) = some after) :
    after.outside.live = before.outside.live.map (fun lease ↦
      if summary.borrowed.contains lease.key then {lease with busyUntil := summary.finish}
      else lease) ∧ after.frames = before.frames ++ [(id, summary)] ∧
      summary.start ≤ summary.finish := by
  obtain ⟨pair, changed, result⟩ := Option.bind_eq_some_iff.mp accepted
  simp only [CallMemory.transition] at changed
  split at changed
  · rename_i admitted
    have valid := admitted
    simp only [Bool.and_eq_true] at valid
    have interval := valid.1.1.1.1.1
    simp only [CallMemory.Summary.valid, Bool.and_eq_true, decide_eq_true_eq] at interval
    cases Option.some.inj changed
    cases Option.some.inj result
    exact ⟨rfl, rfl, interval.1.1.1.1.1.1⟩
  · contradiction

/-- Call entry adds one empty private frame and locks borrowed keys, keeping physical ownership. -/
def enter {timing : SysParams} {env : String → Nat}
    {before after : CallMemory.State} {physical : Ledger}
    (snapshot : CallMemoryReturn.ReadySnapshot before physical)
    (callee : CallMemoryRefinement.LocalSnapshot)
    (empty : CallMemoryReturn.privateLeases callee = [])
    (unique : (before.outside.live.map Lease.key).Nodup)
    (accepted : CallMemory.step timing env before (.enter callee.id callee.summary) = some after) :
    CallMemoryReturn.ReadySnapshot after physical := by
  have shape := entry_shape accepted
  refine ⟨snapshot.locals ++ [callee], ?_, snapshot.outside, ?_, ?_, ?_⟩
  · simp [shape.2.1, snapshot.frames, CallMemoryRefinement.LocalSnapshot.frame]
  · rw [shape.1]
    simpa only [List.map_map, Function.comp_def, apply_ite, ite_self] using! snapshot.outsideKeys
  · intro actual member
    obtain ⟨expected, expectedMember, key, ready⟩ := snapshot.outsideReady actual member
    let locked := if callee.summary.borrowed.contains expected.key then
      {expected with busyUntil := callee.summary.finish} else expected
    refine ⟨locked, ?_, ?_, ?_⟩
    · rw [shape.1]
      exact List.mem_map.mpr ⟨expected, expectedMember, rfl⟩
    · simp [locked, apply_ite, key]
    · dsimp [locked]
      split
      · rename_i borrowed
        have oldReady := available_member_ready unique expectedMember
          (entry_borrowed_ready accepted expected.key (List.contains_iff_mem.mp borrowed))
        exact ready.trans (oldReady.trans shape.2.2)
      · exact ready
  · simpa [CallMemoryReturn.owned, List.flatMap_append, empty] using! snapshot.ownership

#verify_clean initial_private_empty
#verify_clean initialSnapshot_empty
#verify_clean available_member_ready
#verify_clean entry_shape
#verify_clean enter
#verify_clean entry_borrowed_ready
#verify_clean entry_physical_ready
end FormalRV.QParamSpecSys.CallEntryReadiness
