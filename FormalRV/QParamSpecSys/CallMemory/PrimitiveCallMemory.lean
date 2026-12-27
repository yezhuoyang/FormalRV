import FormalRV.QParamSpecSys.CallMemory.CallMemory

/-!
# Primitive lifetime derivations in the call-memory interpreter

This module reuses a primitive lifetime derivation for the canonical call-memory interpreter: `state`
embeds a ledger, `step` and `run` transfer the derivation, and `certificate`, `from_ordered` and
`of_storage` build call-memory certificates. The incoming allocation, readiness times, order and recorded
peak are unchanged. This rule requires an event stream consisting entirely of primitives
(`unsorted_primitives`, `events_primitives`); it cannot erase opaque call frames.
-/
namespace FormalRV.QParamSpecSys.PrimitiveCallMemory
open FormalRV.System.SysProg
set_option autoImplicit false

def state (ledger : Lifetimes.Ledger) : CallMemory.State := ⟨ledger, [], ledger.peak⟩

theorem step {timing : SysParams} {env : String → Nat}
    {before after : Lifetimes.Ledger} {op : SysOp}
    (accepted : Lifetimes.step timing env before op = some after) :
    CallMemory.step timing env (state before) (.primitive op) = some (state after) := by
  have peak : max before.peak after.live.length = after.peak := by
    rw [Lifetimes.step_eq_advance accepted]
    rfl
  simp [CallMemory.step, CallMemory.transition, CallMemory.unprotected,
    CallMemory.demand, state, accepted, peak]

theorem run {timing : SysParams} {env : String → Nat}
    {before after : Lifetimes.Ledger} {ops : List SysOp}
    (accepted : Lifetimes.run timing env ops before = some after) :
    CallMemory.run timing env (ops.map CallMemory.Event.primitive) (state before) =
      some (state after) := by
  induction ops generalizing before with
  | nil => cases Option.some.inj accepted; rfl
  | cons op ops ih =>
      obtain ⟨middle, head, tail⟩ := Option.bind_eq_some_iff.mp accepted
      simp only [List.map_cons, CallMemory.run, step head, Option.bind_some]
      exact ih tail

/-- The exact sorted-event equation prevents applying a primitive derivation to an opaque call.
The resulting certificate retains the original physical ledger and its complete peak. -/
def certificate {timing : SysParams} {env : String → Nat}
    {actions : List CallMemory.Action} {inputs : List Lifetimes.Key}
    {ops : List SysOp} {after : Lifetimes.Ledger}
    (ordered : CallMemory.events env actions = ops.map CallMemory.Event.primitive)
    (accepted : Lifetimes.run timing env ops (Lifetimes.initial inputs) = some after)
    (unique : Lifetimes.unique inputs = true) :
    CallMemory.Certificate timing env actions inputs where
  final := state after
  executed := by rw [ordered]; exact run accepted
  uniqueInputs := unique
  closed := rfl

theorem unsorted_primitives (ops : List SysOp) :
    CallMemory.unsorted (ops.map CallMemory.Action.primitive) =
      ops.map CallMemory.Event.primitive := by
  rw [CallMemory.unsorted, ← List.map_zipIdx, List.flatMap_map]
  change (ops.zipIdx.flatMap fun pair ↦ [CallMemory.Event.primitive pair.1]) = _
  rw [← List.map_eq_flatMap]
  simpa only [List.map_map, Function.comp_def] using!
    congrArg (List.map CallMemory.Event.primitive) (List.zipIdx_map_fst 0 ops)

/-- Primitive events have one common tie rank, so the existing stable lifetime order is exact. -/
theorem events_primitives (env : String → Nat) (ops : List SysOp) :
    CallMemory.events env (ops.map CallMemory.Action.primitive) =
      (CallLifetimeContract.ordered env ops).map CallMemory.Event.primitive := by
  rw [CallMemory.events, unsorted_primitives, StableSort.byTimeRank_eq,
    CallLifetimeContract.ordered, StableSort.byTime_eq]
  symm
  apply List.map_insertionSort
  intro a _ b _
  simp only [CallMemory.Event.time, CallMemory.Event.rank]
  omega

def from_ordered {timing : SysParams} {env : String → Nat}
    {inputs : List Lifetimes.Key} {ops : List SysOp} {after : Lifetimes.Ledger}
    (accepted : Lifetimes.run timing env (CallLifetimeContract.ordered env ops)
      (Lifetimes.initial inputs) = some after)
    (unique : Lifetimes.unique inputs = true) :
    CallMemory.Certificate timing env (ops.map CallMemory.Action.primitive) inputs :=
  certificate (events_primitives env ops) accepted unique

/-- A primitive gadget's checked storage contract supplies its exact memory execution directly.
This is valid only for its primitive action list; a parent with opaque calls keeps its own proof. -/
def of_storage {timing : SysParams} {env : String → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops) :
    CallMemory.Certificate timing env (ops.map CallMemory.Action.primitive)
      (CallLifetimeContract.borrowed env (CallLifetimeContract.ordered env ops)) :=
  from_ordered storage.lifetime storage.inputsUnique

#verify_clean step
#verify_clean run
#verify_clean certificate
#verify_clean unsorted_primitives
#verify_clean events_primitives
#verify_clean from_ordered
#verify_clean of_storage
end FormalRV.QParamSpecSys.PrimitiveCallMemory
