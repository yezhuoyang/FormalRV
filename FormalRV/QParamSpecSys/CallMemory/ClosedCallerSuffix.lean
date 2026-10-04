import FormalRV.QParamSpecSys.CallMemory.ClosedCallerAssembly

/-! Passive instruction suffixes preserve a closed caller's exact memory and historical peak.
Canonical lifetime shape, duration and ordering are still required. Their protocol and service
effects are separate obligations; empty quantum footprints do not erase those effects. -/
namespace FormalRV.QParamSpecSys.ClosedCallerSuffix
open FormalRV.System.SysProg Lifetimes CallMemory CallMemoryClosedFamily
set_option autoImplicit false

def Healthy (state : CallMemory.State) : Prop :=
  state.outside.live.length ≤ state.outside.peak ∧ state.outside.peak ≤ state.peak

theorem initial_healthy (inputs : List Key) : Healthy (CallMemory.initial inputs) := by
  simp [Healthy, CallMemory.initial, Lifetimes.initial]

theorem returned_healthy {state : CallMemory.State} (healthy : Healthy state) (summary : Summary) :
    Healthy (returned state summary) := by
  constructor
  · change (locked state summary).length ≤ max state.outside.peak state.outside.live.length
    rw [locked_length]
    exact Nat.le_max_right _ _
  · change max state.outside.peak state.outside.live.length ≤
      max state.peak (state.outside.live.length + summary.privateSlots)
    exact max_le (healthy.2.trans (Nat.le_max_left _ _))
      ((Nat.le_add_right _ _).trans (Nat.le_max_right _ _))

def after (env : String → Nat) (state : CallMemory.State) : List SysOp → CallMemory.State
  | [] => state
  | op :: ops => after env (ClosedCallerAssembly.passiveAfter env state op) ops

theorem unchanged (env : String → Nat) (state : CallMemory.State) (ops : List SysOp) :
    (after env state ops).outside.live = state.outside.live ∧
    (after env state ops).outside.peak = state.outside.peak ∧
    (after env state ops).frames = state.frames ∧ (after env state ops).peak = state.peak := by
  induction ops generalizing state with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons op ops ih => exact ih (ClosedCallerAssembly.passiveAfter env state op)

theorem healthy_after (env : String → Nat) {state : CallMemory.State} (ops : List SysOp)
    (healthy : Healthy state) : Healthy (after env state ops) := by
  obtain ⟨live, localPeak, _, peak⟩ := unchanged env state ops
  simpa only [Healthy, live, localPeak, peak] using healthy

theorem clock_bound (env : String → Nat) (state : CallMemory.State) (ops : List SysOp)
    (deadline : Nat) (initial : state.outside.lastStart ≤ deadline)
    (ends : ∀ op ∈ ops, op.startAt.toNs env ≤ deadline) :
    (after env state ops).outside.lastStart ≤ deadline := by
  induction ops generalizing state with
  | nil => exact initial
  | cons op ops ih =>
      exact ih _ (ends op (by simp)) (fun next member ↦ ends next (by simp [member]))

theorem closed_after (env : String → Nat) {inputs : List Key} {state : CallMemory.State}
    {time bound : Nat} (closed : Closed inputs time bound state) (ops : List SysOp)
    (deadline : Nat) (later : time ≤ deadline) (ends : ∀ op ∈ ops, op.startAt.toNs env ≤ deadline) :
    Closed inputs deadline bound (after env state ops) := by
  obtain ⟨live, localPeak, frames, peak⟩ := unchanged env state ops
  refine ⟨frames.trans closed.frames, ?_, ?_, clock_bound env state ops deadline
    (closed.clock.trans later) ends, ?_, ?_⟩
  · rw [live]; exact closed.keys
  · rw [live]; intro lease member; exact (closed.ready lease member).trans later
  · rw [localPeak]; exact closed.localPeak
  · rw [peak]; exact closed.peak

theorem run {timing : SysParams} {env : String → Nat} {state : CallMemory.State}
    (ops : List SysOp) (closed : state.frames = []) (healthy : Healthy state)
    (empty : ∀ op ∈ ops, LifetimePassiveSuffix.emptyFootprint env op)
    (shape : ∀ op ∈ ops, shapeOK env op = true)
    (duration : ∀ op ∈ ops, (match op.kind with
      | .releaseAncilla _ => true | _ => decide (0 < opHoldNsAt timing env op.kind)) = true)
    (later : ∀ op ∈ ops, state.outside.lastStart ≤ op.startAt.toNs env)
    (ordered : ops.Pairwise (fun a b ↦ a.startAt.toNs env ≤ b.startAt.toNs env)) :
    CallMemory.run timing env (ops.map Event.primitive) state = some (after env state ops) := by
  induction ops generalizing state with
  | nil => rfl
  | cons op ops ih =>
      obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
      have head := ClosedCallerAssembly.passive_step closed healthy.1 healthy.2
        (empty op (by simp)) (shape op (by simp)) (later op (by simp)) (duration op (by simp))
      simp only [List.map_cons, CallMemory.run, head, Option.bind_some]
      exact ih closed healthy
        (fun next member ↦ empty next (by simp [member]))
        (fun next member ↦ shape next (by simp [member]))
        (fun next member ↦ duration next (by simp [member])) before rest

#verify_clean initial_healthy
#verify_clean returned_healthy
#verify_clean unchanged
#verify_clean healthy_after
#verify_clean clock_bound
#verify_clean closed_after
#verify_clean run
end FormalRV.QParamSpecSys.ClosedCallerSuffix
