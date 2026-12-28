import FormalRV.QParamSpecSys.CallMemory.CallBorrowedPreservation

/-!
# Opaque call frames in the memory ledger

This module defines the opaque-call memory ledger: call frames reserve private memory until return,
and direct operations reuse `Lifetimes`. A call is described by a `Summary`, the trace by `Action`
and `Event` (sorted by `events`), and the ledger by `State` with `transition`, `step` and `run`. It
proves peak monotonicity and demand bounds (`run_peak_mono`, `run_demand_bound`) and defines the
`Certificate` produced by `certify` (`certify_eq`, `Certificate.prefix_bound`,
`Certificate.prefix_exists`).
-/
namespace FormalRV.QParamSpecSys.CallMemory
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false

structure Summary where
  start : Nat
  finish : Nat
  borrowed : List Key
  privateKeys : List Key
  privateSlots : Nat
  outputs : List Lease
  deriving DecidableEq, Repr

def Summary.footprint (summary : Summary) : List Key := summary.borrowed ++ summary.privateKeys

def Summary.valid (summary : Summary) : Bool :=
  decide (summary.start ≤ summary.finish) && unique summary.borrowed &&
    unique summary.privateKeys &&
    summary.borrowed.all (fun key ↦ !summary.privateKeys.contains key) &&
    unique (summary.outputs.map Lease.key) &&
    summary.outputs.all (fun lease ↦ summary.privateKeys.contains lease.key &&
      decide (lease.busyUntil ≤ summary.finish)) &&
    decide (summary.outputs.length ≤ summary.privateSlots)

inductive Action where
  | primitive (op : SysOp)
  | call (summary : Summary)
  deriving DecidableEq

inductive Event where
  | primitive (op : SysOp)
  | enter (id : Nat) (summary : Summary)
  | leave (id : Nat) (summary : Summary)
  deriving DecidableEq

def Event.time (env : String → Nat) : Event → Nat
  | .primitive op => op.startAt.toNs env
  | .enter _ summary => summary.start
  | .leave _ summary => summary.finish

/-- Positive returns precede new work at the same time; zero calls keep entry/return order. -/
def Event.rank : Event → Nat
  | .leave _ summary => if summary.start < summary.finish then 0 else 1
  | _ => 1

def unsorted (actions : List Action) : List Event :=
  actions.zipIdx.flatMap (fun (action, id) ↦ match action with
    | .primitive op => [.primitive op]
    | .call summary => [.enter id summary, .leave id summary])

def events (env : String → Nat) (actions : List Action) : List Event :=
  StableSort.byTimeRank (Event.time env) Event.rank (unsorted actions)

theorem events_perm (env : String → Nat) (actions : List Action) :
    (events env actions).Perm (unsorted actions) := by
  rw [events, StableSort.byTimeRank_eq]
  exact List.perm_insertionSort _ _

structure State where
  outside : Ledger
  frames : List (Nat × Summary)
  peak : Nat
  deriving DecidableEq

def demand (state : State) : Nat :=
  state.outside.live.length + (state.frames.map (fun frame ↦ frame.2.privateSlots)).sum

def initial (inputs : List Key) : State := ⟨Lifetimes.initial inputs, [], inputs.length⟩

def unprotected (state : State) (keys : List Key) : Bool :=
  state.frames.all (fun frame ↦ keys.all (fun key ↦ !frame.2.footprint.contains key))

def transition (timing : SysParams) (env : String → Nat) (state : State) :
    Event → Option (Ledger × List (Nat × Summary))
  | .primitive op => do
      if !(unprotected state (LifetimeFrame.touched env op)) then none else
        return (← Lifetimes.step timing env state.outside op, state.frames)
  | .enter id summary =>
      if summary.valid && decide (state.outside.lastStart ≤ summary.start) &&
          !state.frames.any (fun frame ↦ frame.1 == id) &&
          summary.borrowed.all (available state.outside summary.start) &&
          summary.privateKeys.all (fun key ↦
            !state.outside.live.any (fun lease ↦ lease.key == key)) &&
          unprotected state summary.footprint then
        let live := state.outside.live.map (fun lease ↦
          if summary.borrowed.contains lease.key then {lease with busyUntil := summary.finish}
          else lease)
        some ({state.outside with live := live, lastStart := summary.start},
          state.frames ++ [(id, summary)])
      else none
  | .leave id summary =>
      if state.frames.any (fun frame ↦ decide (frame = (id, summary))) &&
          decide (state.outside.lastStart ≤ summary.finish) &&
          summary.borrowed.all (available state.outside summary.finish) &&
          summary.outputs.all (fun output ↦
            !state.outside.live.any (fun lease ↦ lease.key == output.key)) then
        let live := state.outside.live ++ summary.outputs.map
          (fun lease ↦ {lease with busyUntil := summary.finish})
        some (⟨live, max state.outside.peak live.length, summary.finish⟩,
          state.frames.filter (fun frame ↦ frame.1 != id))
      else none

def step (timing : SysParams) (env : String → Nat) (state : State) (event : Event) :
    Option State := do
  let (outside, frames) ← transition timing env state event
  let updated : State := ⟨outside, frames, state.peak⟩
  return {updated with peak := max state.peak (demand updated)}

def run (timing : SysParams) (env : String → Nat) : List Event → State → Option State
  | [], state => some state
  | event :: rest, state => (step timing env state event).bind (run timing env rest)

theorem step_peak_mono {timing : SysParams} {env : String → Nat} {before after : State}
    {event : Event} (accepted : step timing env before event = some after) :
    before.peak ≤ after.peak := by
  obtain ⟨pair, _, result⟩ := Option.bind_eq_some_iff.mp accepted
  cases Option.some.inj result
  exact Nat.le_max_left _ _

theorem step_demand_bound {timing : SysParams} {env : String → Nat} {before after : State}
    {event : Event} (accepted : step timing env before event = some after) :
    demand after ≤ after.peak := by
  obtain ⟨pair, _, result⟩ := Option.bind_eq_some_iff.mp accepted
  cases Option.some.inj result
  exact Nat.le_max_right _ _

theorem run_peak_mono {timing : SysParams} {env : String → Nat} {before after : State}
    {trace : List Event} (accepted : run timing env trace before = some after) :
    before.peak ≤ after.peak := by
  induction trace generalizing before with
  | nil => cases Option.some.inj accepted; exact Nat.le_refl _
  | cons event rest ih =>
      obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
      exact (step_peak_mono first).trans (ih tail)

theorem run_demand_bound {timing : SysParams} {env : String → Nat} {before after : State}
    {trace : List Event} (incoming : demand before ≤ before.peak)
    (accepted : run timing env trace before = some after) : demand after ≤ after.peak := by
  induction trace generalizing before with
  | nil => cases Option.some.inj accepted; exact incoming
  | cons event rest ih =>
      obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp accepted
      exact ih (step_demand_bound first) tail

theorem run_append (timing : SysParams) (env : String → Nat) (front rest : List Event)
    (before : State) : run timing env (front ++ rest) before =
      (run timing env front before).bind (run timing env rest) := by
  induction front generalizing before with
  | nil => rfl
  | cons event front ih => simp [run, ih, Option.bind_assoc]

structure Certificate (timing : SysParams) (env : String → Nat)
    (actions : List Action) (inputs : List Key) where
  final : State
  executed : run timing env (events env actions) (initial inputs) = some final
  uniqueInputs : unique inputs = true
  closed : final.frames = []

def certify (timing : SysParams) (env : String → Nat) (actions : List Action)
    (inputs : List Key) : Option (Certificate timing env actions inputs) := do
  if uniqueInputs : unique inputs then
    match executed : run timing env (events env actions) (initial inputs) with
    | none => none
    | some final =>
      if closed : final.frames = [] then return ⟨final, executed, uniqueInputs, closed⟩ else none
  else none

/-- Every canonical certificate is exactly the result of the executable memory checker. -/
theorem certify_eq {timing : SysParams} {env : String → Nat}
    {actions : List Action} {inputs : List Key}
    (certificate : Certificate timing env actions inputs) :
    certify timing env actions inputs = some certificate := by
  rcases certificate with ⟨final, executed, uniqueInputs, closed⟩
  simp only [certify, uniqueInputs, dite_true]
  split
  · rename_i failed
    rw [executed] at failed
    contradiction
  · rename_i result observed
    have equal : result = final := Option.some.inj (observed.symm.trans executed)
    subst result
    rw [dite_eq_left closed]
    rfl

/-- Every event prefix obeys the same full-frame peak; internal child releases are absent here. -/
theorem Certificate.prefix_bound {timing : SysParams} {env : String → Nat}
    {actions : List Action} {inputs : List Key}
    (certificate : Certificate timing env actions inputs)
    {front rest : List Event} {middle : State} (partition : events env actions = front ++ rest)
    (prefixRun : run timing env front (initial inputs) = some middle) :
    demand middle ≤ certificate.final.peak := by
  have completed := certificate.executed
  rw [partition, run_append, prefixRun, Option.bind_some] at completed
  exact (run_demand_bound (by simp [initial, demand, Lifetimes.initial]) prefixRun).trans
    (run_peak_mono completed)

/-- Successful admission supplies a reachable state for every prefix, without a run premise. -/
theorem Certificate.prefix_exists {timing : SysParams} {env : String → Nat}
    {actions : List Action} {inputs : List Key}
    (certificate : Certificate timing env actions inputs)
    {front rest : List Event} (partition : events env actions = front ++ rest) :
    ∃ middle, run timing env front (initial inputs) = some middle ∧
      demand middle ≤ certificate.final.peak := by
  have completed := certificate.executed
  rw [partition, run_append] at completed
  obtain ⟨middle, ran, _⟩ := Option.bind_eq_some_iff.mp completed
  exact ⟨middle, ran, certificate.prefix_bound partition ran⟩

#verify_clean Certificate.prefix_exists
#verify_clean events_perm
#verify_clean step_peak_mono
#verify_clean step_demand_bound
#verify_clean run_peak_mono
#verify_clean run_demand_bound
#verify_clean run_append
#verify_clean certify_eq
#verify_clean Certificate.prefix_bound
end FormalRV.QParamSpecSys.CallMemory
