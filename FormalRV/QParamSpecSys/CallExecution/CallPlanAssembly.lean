import FormalRV.QParamSpecSys.CallExecution.CallMixedExecution

/-!
# Assembly of mixed ordering proofs from admission certificates

This module assembles mixed ordering proofs from the certificates kept by source admission. `Item`,
`Event`, `schedule` and `select` order the events, `build` produces a `Built` plan, and
`assembleSource` with `source_execution` applies it to an admitted source. The builder checks
reservation transitions and local instruction order. It never executes the global physical ledger:
`Plan.from_initial` constructs that run from the resulting proof (`Built.from_initial`).
-/
namespace FormalRV.QParamSpecSys.CallPlanAssembly
open FormalRV.System.SysProg CallMixedExecution SourceServices Materialize
open FormalRV.QParamSys.Parser
set_option autoImplicit false

inductive Item (timing : SysParams) (env : String → Nat) where
  | primitive (op : SysOp)
  | call (contract : Contract timing env)

def Item.action {timing : SysParams} {env : String → Nat} :
    Item timing env → CallMemory.Action
  | .primitive op => .primitive op
  | .call contract => .call contract.summary

def Item.ops {timing : SysParams} {env : String → Nat} : Item timing env → List SysOp
  | .primitive op => [op]
  | .call contract => contract.ops

def entryItem {timing : SysParams} {globals : Bindings} {fields : List (String × Nat)}
    {extra : MachineContract.Axis → SysOp → Nat}
    {group : GadgetServices.CertifiedGroup timing (envOf globals) extra}
    {action : CallMemory.Action}
    (entry : EntryEvidence timing globals fields extra group action) :
    Item timing (envOf globals) := by
  cases entry with
  | primitive op actual => exact .primitive op
  | call name actions storage memory bound =>
      exact .call ⟨fields, name, group.reservation.startNs, group.reservation.finishNs,
        group.ops, actions, storage, memory, bound⟩

def entries {timing : SysParams} {globals : Bindings} {fields : List (String × Nat)}
    {extra : MachineContract.Axis → SysOp → Nat} {groups : Groups timing globals extra}
    {actions : List CallMemory.Action}
    (registry : Registry timing globals fields extra groups actions) :
    List (Item timing (envOf globals)) :=
  match registry with
  | .nil => []
  | .cons entry tail => entryItem entry :: entries tail

theorem entries_exact {timing : SysParams} {globals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {groups : Groups timing globals extra} {actions : List CallMemory.Action}
    (registry : Registry timing globals fields extra groups actions) :
    (entries registry).map Item.action = actions ∧
      (entries registry).flatMap Item.ops = groups.flatMap GadgetServices.CertifiedGroup.ops := by
  induction registry with
  | nil => exact ⟨rfl, rfl⟩
  | cons entry tail ih =>
    cases entry with
    | primitive op actual => simp [entries, entryItem, Item.action, Item.ops, actual, ih]
    | call name actions storage memory bound =>
      simp [entries, entryItem, Item.action, Item.ops, Contract.summary, ih]

inductive Event (timing : SysParams) (env : String → Nat) where
  | caller (op : SysOp)
  | enter (id : Nat) (contract : Contract timing env)
  | internal (id start finish : Nat) (op : SysOp)
  | leave (id start finish : Nat)

def Event.ops {timing : SysParams} {env : String → Nat} : Event timing env → List SysOp
  | .caller op | .internal _ _ _ op => [op]
  | _ => []

def Event.time {timing : SysParams} {env : String → Nat} : Event timing env → Nat
  | .caller op | .internal _ _ _ op => op.startAt.toNs env
  | .enter _ contract => contract.start
  | .leave _ _ finish => finish

/-- Finish-time internal releases precede their return, which precedes new caller work.
Zero-span calls retain entry/body/return order. -/
def Event.rank {timing : SysParams} {env : String → Nat} : Event timing env → Nat
  | .internal _ start finish op =>
      if start < finish ∧ op.startAt.toNs env = finish then 0 else 1
  | .leave _ start finish => if start < finish then 0 else 1
  | _ => 1

def itemEvents {timing : SysParams} {env : String → Nat} (id : Nat) :
    Item timing env → List (Event timing env)
  | .primitive op => [.caller op]
  | .call contract => .enter id contract ::
      (CallLifetimeContract.ordered env contract.ops).map
        (Event.internal id contract.start contract.finish) ++
      [.leave id contract.start contract.finish]

def unsorted {timing : SysParams} {env : String → Nat} :
    Nat → List (Item timing env) → List (Event timing env)
  | _, [] => []
  | id, item :: rest => itemEvents id item ++ unsorted (id + 1) rest

def schedule {timing : SysParams} {env : String → Nat} (items : List (Item timing env)) :=
  StableSort.byTimeRank Event.time Event.rank (unsorted 0 items)

theorem itemEvents_exact {timing : SysParams} {env : String → Nat}
    (id : Nat) (item : Item timing env) :
    ((itemEvents id item).flatMap Event.ops).Perm item.ops := by
  cases item with
  | primitive op => exact List.Perm.refl _
  | call contract =>
    simpa [itemEvents, Event.ops, Item.ops, List.flatMap_map] using
      CallLifetimeContract.ordered_perm env contract.ops

theorem unsorted_exact {timing : SysParams} {env : String → Nat}
    (items : List (Item timing env)) (id : Nat) :
    ((unsorted id items).flatMap Event.ops).Perm (items.flatMap Item.ops) := by
  induction items generalizing id with
  | nil => exact .refl _
  | cons item rest ih =>
    simpa only [unsorted, List.flatMap_append, List.flatMap_cons] using
      (itemEvents_exact id item).append (ih (id + 1))

theorem schedule_exact {timing : SysParams} {env : String → Nat}
    (items : List (Item timing env)) :
    ((schedule items).flatMap Event.ops).Perm (items.flatMap Item.ops) := by
  rw [schedule, StableSort.byTimeRank_eq]
  exact ((List.perm_insertionSort _ _).flatMap_right Event.ops).trans (unsorted_exact items 0)

structure Selected {timing : SysParams} {env : String → Nat}
    (id : Nat) (active : List (Cursor timing env)) where
  front : List (Cursor timing env)
  cursor : Cursor timing env
  rest : List (Cursor timing env)
  partition : active = front ++ cursor :: rest
  named : cursor.id = id

def select {timing : SysParams} {env : String → Nat} (id : Nat) :
    (active : List (Cursor timing env)) → Option (Selected id active)
  | [] => none
  | cursor :: rest =>
      if named : cursor.id = id then some ⟨[], cursor, rest, rfl, named⟩ else do
        let found ← select id rest
        return ⟨cursor :: found.front, found.cursor, found.rest,
          by simp [found.partition], found.named⟩

structure Built (timing : SysParams) (env : String → Nat) (limit : Nat)
    (active : List (Cursor timing env)) (before : CallMemory.State) (clock : Nat)
    (events : List (Event timing env)) where
  final : List (Cursor timing env)
  after : CallMemory.State
  finalClock : Nat
  plan : Plan timing env limit active before clock (events.flatMap Event.ops)
    final after finalClock

theorem reindex {timing : SysParams} {env : String → Nat} {limit : Nat}
    {a b final : List (Cursor timing env)} {before after : CallMemory.State}
    {clock finalClock : Nat} {ops : List SysOp} (same : a = b)
    (plan : Plan timing env limit b before clock ops final after finalClock) :
    Plan timing env limit a before clock ops final after finalClock := by
  subst b
  exact plan

/-- Failure is explicit for missing owners, changed instruction order, over-capacity reservations,
premature returns, or backward time. Success carries the existing inductive ordering proof. -/
def build (timing : SysParams) (env : String → Nat) (limit : Nat) :
    (events : List (Event timing env)) → (active : List (Cursor timing env)) →
    (before : CallMemory.State) → (clock : Nat) →
      Option (Built timing env limit active before clock events)
  | [], active, before, clock => some ⟨active, before, clock, .nil⟩
  | event :: events, active, before, clock =>
    match event with
    | .caller op =>
      match accepted : CallMemory.step timing env before (.primitive op) with
      | none => none
      | some middle =>
        if capacity : CallMemory.demand middle ≤ limit then
          if later : clock ≤ op.startAt.toNs env then do
            let result ← build timing env limit events active middle (op.startAt.toNs env)
            return ⟨result.final, result.after, result.finalClock,
              .caller accepted capacity later result.plan⟩
          else none
        else none
    | .enter id contract =>
      match accepted : CallMemory.step timing env before (.enter id contract.summary) with
      | none => none
      | some middle =>
        if CallMemory.demand middle ≤ limit then
          if later : clock ≤ contract.start then do
            let result ← build timing env limit events
              (active ++ [Cursor.initial id contract]) middle clock
            return ⟨result.final, result.after, result.finalClock,
              .enter id contract accepted later result.plan⟩
          else none
        else none
    | .internal id _ _ op => do
      let found ← select id active
      let cursor := found.cursor
      if next : cursor.todo = op :: cursor.todo.tail then
        if capacity : CallMemory.demand before ≤ limit then
          if later : clock ≤ op.startAt.toNs env then do
            let result ← build timing env limit events
              (found.front ++ cursor.advance op cursor.todo.tail next :: found.rest)
              before (op.startAt.toNs env)
            return ⟨result.final, result.after, result.finalClock, reindex found.partition
              (Plan.internal cursor op cursor.todo.tail next capacity later result.plan)⟩
          else none
        else none
      else none
    | .leave id _ _ => do
      let found ← select id active
      let cursor := found.cursor
      if finished : cursor.todo = [] then
        match accepted : CallMemory.step timing env before
          (.leave cursor.id cursor.contract.summary) with
        | none => none
        | some middle => do
          let result ← build timing env limit events (found.front ++ found.rest) middle clock
          return ⟨result.final, result.after, result.finalClock, reindex found.partition
            (Plan.leave cursor finished accepted result.plan)⟩
      else none

theorem Built.from_initial {timing : SysParams} {env : String → Nat} {limit : Nat}
    {inputs : List Lifetimes.Key} {events : List (Event timing env)}
    (built : Built timing env limit [] (CallMemory.initial inputs) 0 events)
    (closed : built.final = []) (unique : Lifetimes.unique inputs = true) :
    ∃ output, Lifetimes.run timing env (events.flatMap Event.ops)
      (Lifetimes.initial inputs) = some output ∧
      output.peak ≤ max inputs.length limit ∧
      (output.live.map Lifetimes.Lease.key).Perm
        (built.after.outside.live.map Lifetimes.Lease.key) ∧ built.after.frames = [] := by
  exact (closed ▸ built.plan).from_initial unique

def sourceEvents {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : MachineContract.Supply} {file : SysFile}
    (source : SourceServices.Certificate timing extra fields supply file) :=
  schedule (entries source.block.registry)

def sourceInputs {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : MachineContract.Supply} {file : SysFile}
    (source : SourceServices.Certificate timing extra fields supply file) :=
  VerifiedResources.dataInputs (source.totals.data.eval file.env)

abbrev SourceBuilt {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : MachineContract.Supply} {file : SysFile}
    (source : SourceServices.Certificate timing extra fields supply file) :=
  { result : Built timing file.env (min supply.qubits source.budget.qubits)
      [] (CallMemory.initial (sourceInputs source)) 0 (sourceEvents source) // result.final = [] }

/-- No hand-written event list, call lookup, or ordering proof is an input. -/
def assembleSource {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : MachineContract.Supply} {file : SysFile}
    (source : SourceServices.Certificate timing extra fields supply file) :
    Option (SourceBuilt source) := do
  let result ← build timing file.env (min supply.qubits source.budget.qubits)
    (sourceEvents source) [] (CallMemory.initial (sourceInputs source)) 0
  match closed : result.final with
  | [] => return ⟨result, closed⟩
  | _ :: _ => none

/-- Source admission and local call contracts construct physical execution of the generated
schedule, with both the machine capacity and authored program qubit budget. -/
theorem source_execution {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : MachineContract.Supply} {file : SysFile}
    {source : SourceServices.Certificate timing extra fields supply file}
    (assembled : SourceBuilt source) :
    ((sourceEvents source).flatMap Event.ops).Perm
      (source.block.groups.flatMap GadgetServices.CertifiedGroup.ops) ∧
    ∃ output, Lifetimes.run timing file.env ((sourceEvents source).flatMap Event.ops)
      (Lifetimes.initial (sourceInputs source)) = some output ∧
      output.peak ≤ supply.qubits ∧ output.peak ≤ source.budget.qubits ∧
      (output.live.map Lifetimes.Lease.key).Perm
        (assembled.val.after.outside.live.map Lifetimes.Lease.key) := by
  constructor
  · exact (entries_exact source.block.registry).2 ▸ schedule_exact _
  · obtain ⟨output, ran, peak, ownership, _⟩ := assembled.val.from_initial assembled.property
      (VerifiedResources.dataInputs_unique _)
    have initialBound : (sourceInputs source).length ≤ source.memory.final.peak :=
      CallMemory.run_peak_mono source.memory.executed
    have bound : (sourceInputs source).length ≤ min supply.qubits source.budget.qubits :=
      le_min (initialBound.trans source.memoryCapacity) (initialBound.trans source.memoryBudget)
    have peakBound := peak.trans (max_le bound (Nat.le_refl _))
    exact ⟨output, ran, peakBound.trans (Nat.min_le_left _ _),
      peakBound.trans (Nat.min_le_right _ _), ownership⟩

theorem closed_of_keys {physical reserved : Lifetimes.Ledger}
    (keys : (physical.live.map Lifetimes.Lease.key).Perm
      (reserved.live.map Lifetimes.Lease.key))
    (closed : VerifiedResources.closed reserved = true) :
    VerifiedResources.closed physical = true := by
  have same := keys.all_eq (f := fun key ↦ key.1 == Reg.data)
  simp only [List.all_map] at same
  exact same.trans closed

#verify_clean entries_exact
#verify_clean itemEvents_exact
#verify_clean unsorted_exact
#verify_clean schedule_exact
#verify_clean build
#verify_clean Built.from_initial
#verify_clean assembleSource
#verify_clean source_execution
#verify_clean closed_of_keys
end FormalRV.QParamSpecSys.CallPlanAssembly
