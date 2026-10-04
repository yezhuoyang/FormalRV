import FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly
import FormalRV.QParamSpecSys.CallLeases.CallMemorySeparation
import FormalRV.QParamSpecSys.SourceAssembly.ClosedCallSummaryValidity
import FormalRV.QParamSpecSys.SSA.LifetimeRetirement
import FormalRV.QParamSpecSys.CallMemory.CallEventOrder

/-! A returning gadget transfers its proved output leases to its caller. The rule reads only
the public memory summary, preserves historical peaks and untouched ports, and uses the
canonical entry/return transitions. No callee implementation is evaluated at the call site. -/
namespace FormalRV.QParamSpecSys.ReturningCallBoundary
open FormalRV.System.SysProg Lifetimes CallMemory CallMemoryClosedFamily
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
set_option autoImplicit false

/-- Local physical and opaque-memory proofs imply validity even when private qubits escape
through declared return ports. Borrowed/private identity separation remains explicit. -/
theorem summary_valid {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat}
    {ops : List SysOp} {actions : List Action}
    (saved : CallContractAssembly.LocalProof timing env fields name start finish ops actions)
    (apart : ∀ key ∈ SourceServices.localInputs env ops,
      key ∉ ops.flatMap (LifetimeFrame.opened env)) :
    (SourceServices.memorySummary saved.storage saved.memory).valid = true := by
  let inputs := SourceServices.localInputs env ops
  let outputs := CallLifetimeContract.retained inputs saved.storage.ledger
  have uniqueInputs : inputs.Nodup := of_decide_eq_true saved.storage.inputsUnique
  have uniqueLive := run_unique (initial_unique inputs saved.storage.inputsUnique)
    saved.storage.lifetime
  have uniqueOutputs : (outputs.map Lease.key).Nodup :=
    uniqueLive.sublist (List.filter_sublist.map _)
  have outputPrivate : ∀ lease ∈ outputs,
      lease.key ∈ (ops.flatMap (LifetimeFrame.opened env)).eraseDups := by
    intro lease member
    have live := (List.mem_filter.mp member).1
    have absent : lease.key ∉ inputs := by simpa using (List.mem_filter.mp member).2
    have origin := LifetimeRetirement.live_origin saved.storage.lifetime
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨lease, live, rfl⟩))
    rcases origin with old | allocated
    · exact False.elim (absent (by simpa [PoolRealization.liveKeys, Lifetimes.initial,
        List.map_map, Function.comp_def, inputs, SourceServices.localInputs] using old))
    · apply List.mem_eraseDups.mpr
      exact ((CallLifetimeContract.ordered_perm env ops).flatMap
        (fun _ _ ↦ List.Perm.refl (LifetimeFrame.opened env _))).mem_iff.mp allocated
  have count : outputs.length ≤ saved.memory.final.peak - inputs.length :=
    CallBorrowedPreservation.private_length_bound inputs saved.storage.ledger _ uniqueInputs
      (fun _ member ↦ List.mem_map.mpr (saved.storage.borrowed_present member))
      ((run_live_le_peak (initial_live_le_peak inputs) saved.storage.lifetime).trans
        saved.physicalBound)
  have separate : inputs.all (fun key ↦
      !(ops.flatMap (LifetimeFrame.opened env)).eraseDups.contains key) = true := by
    apply List.all_eq_true.mpr
    intro key member
    simpa using apart key member
  have ready : outputs.all (fun output ↦
      (ops.flatMap (LifetimeFrame.opened env)).eraseDups.contains output.key &&
        decide (output.busyUntil ≤ finish)) = true := by
    apply List.all_eq_true.mpr
    intro lease member
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq]
    exact ⟨outputPrivate lease member,
      saved.storage.returned_ready (List.mem_filter.mp member).1⟩
  simp only [SourceServices.memorySummary, Summary.valid, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨decide_eq_true saved.storage.interval, saved.memory.uniqueInputs⟩,
    decide_eq_true (BorrowedExecution.keys_unique _)⟩, separate⟩,
    decide_eq_true uniqueOutputs⟩, ready⟩, decide_eq_true count⟩

structure Scope (inputs : List Key) (summary : Summary) : Prop where
  valid : summary.valid = true
  borrowed : summary.borrowed ⊆ inputs
  privateApart : ∀ key ∈ summary.privateKeys, key ∉ inputs

def Scope.closed {inputs : List Key} {summary : Summary} (scope : Scope inputs summary) :
    CallMemoryClosedFamily.Scope inputs {summary with outputs := []} := by
  refine ⟨?_, scope.borrowed, scope.privateApart, rfl⟩
  have valid := scope.valid
  simp only [Summary.valid, Bool.and_eq_true] at valid ⊢
  exact ⟨⟨⟨⟨⟨⟨valid.1.1.1.1.1.1, valid.1.1.1.1.1.2⟩,
    valid.1.1.1.1.2⟩, valid.1.1.1.2⟩, by rfl⟩, by rfl⟩, by simp⟩

def returned (state : CallMemory.State) (summary : Summary) : CallMemory.State :=
  let live := locked state summary ++ summary.outputs.map
    (fun lease ↦ {lease with busyUntil := summary.finish})
  ⟨⟨live, max state.outside.peak live.length, summary.finish⟩, [],
    max state.peak (state.outside.live.length + summary.privateSlots)⟩

theorem roundtrip {inputs : List Key} {entry bound : Nat} {state : CallMemory.State}
    {summary : Summary} (timing : SysParams) (env : String → Nat) (id : Nat)
    (incoming : Closed inputs entry bound state) (scope : Scope inputs summary)
    (later : entry ≤ summary.start) :
    run timing env [.enter id summary, .leave id summary] state =
      some (returned state summary) := by
  have ready := borrowed_ready incoming scope.closed later
  have absent := private_absent incoming scope.closed
  have returnReady := locked_borrowed_ready incoming scope.closed
  change summary.borrowed.all (available
    ⟨locked state summary, state.outside.peak, summary.start⟩ summary.finish) = true at returnReady
  have order : summary.start ≤ summary.finish := by
    simpa only using interval scope.closed
  have clock := incoming.clock.trans later
  have outputAbsent : summary.outputs.all (fun output ↦
      !(locked state summary).any (fun lease ↦ lease.key == output.key)) = true := by
    apply List.all_eq_true.mpr
    intro output member
    have privateKey := (CallMemorySeparation.valid_output_keys scope.valid).2
      (List.mem_map.mpr ⟨output, member, rfl⟩)
    have outside := scope.privateApart output.key privateKey
    have none : (locked state summary).any (fun lease ↦ lease.key == output.key) = false := by
      apply List.any_eq_false.mpr
      intro lease present same
      apply outside
      rw [← incoming.keys, ← locked_keys state summary]
      exact List.mem_map.mpr ⟨lease, present, beq_iff_eq.mp same⟩
    simp only [none, Bool.not_false]
  have count : summary.outputs.length ≤ summary.privateSlots := by
    have valid := scope.valid
    simp only [Summary.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.2
  simp only [CallMemory.run, CallMemory.step, CallMemory.transition]
  simp only [incoming.frames, scope.valid, clock, decide_true, List.any_nil, Bool.not_false,
    ready, absent, unprotected, List.all_nil, Bool.and_self, ↓reduceIte,
    List.nil_append]
  change ((some (⟨⟨locked state summary, state.outside.peak, summary.start⟩,
    [(id, summary)], max state.peak (demand
      ⟨⟨locked state summary, state.outside.peak, summary.start⟩, [(id, summary)], state.peak⟩)⟩ :
    CallMemory.State)).bind _) = _
  simp only [Option.bind_some]
  simp [returnReady, outputAbsent, order, returned, demand, locked_length,
    List.length_append, List.length_map, max_assoc,
    Nat.max_eq_left (Nat.add_le_add_left count state.outside.live.length)]

theorem returned_closed {inputs : List Key} {entry bound : Nat} {state : CallMemory.State}
    {summary : Summary} (incoming : Closed inputs entry bound state)
    (scope : Scope inputs summary) (later : entry ≤ summary.start)
    (room : inputs.length + summary.privateSlots ≤ bound) :
    Closed (inputs ++ summary.outputs.map Lease.key) summary.finish bound
      (returned state summary) := by
  have width := input_length incoming
  have count : summary.outputs.length ≤ summary.privateSlots := by
    have valid := scope.valid
    simp only [Summary.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.2
  refine ⟨rfl, ?_, ?_, Nat.le_refl _, ?_, ?_⟩
  · simp only [returned, List.map_append, locked_keys, incoming.keys, List.map_map,
      Function.comp_def]
  · intro lease member
    rcases List.mem_append.mp member with old | new
    · obtain ⟨prior, present, rfl⟩ := List.mem_map.mp old
      split
      · exact Nat.le_refl _
      · have order : summary.start ≤ summary.finish := by
          simpa only using interval scope.closed
        exact (incoming.ready prior present).trans (later.trans order)
    · obtain ⟨prior, _, rfl⟩ := List.mem_map.mp new
      exact Nat.le_refl _
  · simp only [returned, List.length_append, locked_length, List.length_map, width]
    exact max_le incoming.localPeak (by omega)
  · exact max_le incoming.peak (by simpa only [width] using room)

theorem call (timing : SysParams) (env : String → Nat) (summary : Summary)
    (inputs : List Key) (entry bound : Nat) (scope : Scope inputs summary)
    (later : entry ≤ summary.start) (room : inputs.length + summary.privateSlots ≤ bound) :
    Rule timing env (events env [.call summary]) inputs
      (inputs ++ summary.outputs.map Lease.key) entry summary.finish bound := by
  have localRule : CallMemoryRules.Triple timing env [.enter 0 summary, .leave 0 summary]
      (Closed inputs entry bound)
      (Closed (inputs ++ summary.outputs.map Lease.key) summary.finish bound) := by
    intro before incoming
    exact ⟨returned before summary, roundtrip timing env 0 incoming scope later,
      returned_closed incoming scope later room⟩
  intro before incoming coherent
  obtain ⟨after, ran, ready⟩ := CallMemoryPortTransport.triple localRule before incoming
  have canonical : events env [.call summary] = [.enter 0 summary, .leave 0 summary] := by
    rw [CallEventOrder.canonical]
    · rfl
    · have order : summary.start ≤ summary.finish := by
        simpa only using interval scope.closed
      simp [CallEventOrder.check, CallEventOrder.after, unsorted,
        CallMemoryIterations.before, Event.time, Event.rank]
      by_cases positive : summary.start < summary.finish
      · exact Or.inl positive
      · exact Or.inr ⟨by omega, by simp [positive]⟩
  exact ⟨after, canonical ▸ ran, ready, run_coherent coherent ran⟩

/-- Change the public port view and endpoint before specializing to a large saved gadget.
Only these proved interface equalities are transported; the implementation stays opaque. -/
theorem call_named (timing : SysParams) (env : String → Nat) (summary : Summary)
    (inputs outputs : List Key) (entry finish bound : Nat) (scope : Scope inputs summary)
    (later : entry ≤ summary.start) (room : inputs.length + summary.privateSlots ≤ bound)
    (ports : (inputs ++ summary.outputs.map Lease.key).Perm outputs)
    (endpoint : summary.finish = finish) :
    Rule timing env (events env [.call summary]) inputs outputs entry finish bound := by
  intro before incoming coherent
  obtain ⟨after, ran, ready, healthy⟩ :=
    call timing env summary inputs entry bound scope later room before incoming coherent
  exact ⟨after, ran, endpoint ▸ ready.reorder ports, healthy⟩

/-- A producer on an empty caller frame is discharged using public facts only. Keeping
the arithmetic and empty-frame construction here prevents reduction of a concrete summary. -/
theorem from_empty (timing : SysParams) (env : String → Nat) (summary : Summary)
    (outputs : List Key) (entry finish bound : Nat)
    (valid : summary.valid = true) (borrowed : summary.borrowed = [])
    (room : summary.privateSlots ≤ bound)
    (ports : (summary.outputs.map Lease.key).Perm outputs)
    (start : summary.start = entry) (endpoint : summary.finish = finish) :
    Rule timing env (events env [.call summary]) [] outputs entry finish bound := by
  have scope : Scope [] summary :=
    ⟨valid, by rw [borrowed]; intro _ member; exact member, fun _ _ ↦ List.not_mem_nil⟩
  exact call_named timing env summary [] outputs entry finish bound scope
    (start ▸ Nat.le_refl _) (by simpa only [List.length_nil, Nat.zero_add] using room)
    (by simpa only [List.nil_append] using ports) endpoint

#verify_clean summary_valid
#verify_clean Scope.closed
#verify_clean roundtrip
#verify_clean returned_closed
#verify_clean call
#verify_clean call_named
#verify_clean from_empty
end FormalRV.QParamSpecSys.ReturningCallBoundary
