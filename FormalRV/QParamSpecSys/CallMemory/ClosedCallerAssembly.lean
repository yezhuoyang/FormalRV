import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedFamily
import FormalRV.QParamSpecSys.Execution.LifetimePassiveSuffix

/-! Assemble closed caller frames from identity facts and passive memory steps. These rules
reuse the canonical entry/return and lifetime transitions; protocol obligations for passive
instructions, such as decoding, must still be proved separately. -/
namespace FormalRV.QParamSpecSys.ClosedCallerAssembly
open FormalRV.System.SysProg CallMemory Lifetimes CallMemoryClosedFamily
set_option autoImplicit false

theorem full_scope {inputs : List Key} {summary : Summary}
    (initialUnique : unique inputs = true) (ports : summary.borrowed.Perm inputs)
    (privateUnique : unique summary.privateKeys = true)
    (apart : ∀ key ∈ summary.privateKeys, key ∉ inputs)
    (interval : summary.start ≤ summary.finish) (outputs : summary.outputs = []) :
    Scope inputs summary := by
  have borrowedUnique : unique summary.borrowed = true := by
    have distinct : summary.borrowed.Nodup := ports.nodup_iff.mpr (of_decide_eq_true initialUnique)
    exact decide_eq_true distinct
  have disjoint : summary.borrowed.all (fun key ↦ !summary.privateKeys.contains key) = true := by
    apply List.all_eq_true.mpr
    intro key member
    have outside : key ∉ summary.privateKeys := fun privateIn ↦
      apart key privateIn (ports.mem_iff.mp member)
    simp [outside]
  refine ⟨?_, fun _ member ↦ ports.mem_iff.mp member, apart, outputs⟩
  rw [Summary.valid, borrowedUnique, privateUnique, disjoint, outputs]
  simp [unique, interval]

def passiveAfter (env : String → Nat) (state : CallMemory.State) (op : SysOp) : CallMemory.State :=
  {state with outside := {state.outside with lastStart := op.startAt.toNs env}}

theorem passive_step {timing : SysParams} {env : String → Nat}
    {state : CallMemory.State} {op : SysOp}
    (closed : state.frames = [])
    (healthy : state.outside.live.length ≤ state.outside.peak)
    (peak : state.outside.peak ≤ state.peak)
    (empty : LifetimePassiveSuffix.emptyFootprint env op)
    (shape : shapeOK env op = true)
    (later : state.outside.lastStart ≤ op.startAt.toNs env)
    (duration : (match op.kind with
      | .releaseAncilla _ => true
      | _ => decide (0 < opHoldNsAt timing env op.kind)) = true) :
    CallMemory.step timing env state (.primitive op) = some (passiveAfter env state op) := by
  obtain ⟨allocation, workspace, uses, frees⟩ := empty
  have valid : validStep timing env state.outside op = true := by
    simp [validStep, shape, later, allocation, workspace, uses, frees, unique]
    exact duration
  simp only [CallMemory.step, CallMemory.transition, unprotected, closed, List.all_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Lifetimes.step, valid]
  simp [Lifetimes.advance, allocation, workspace, uses, frees, demand, closed,
    passiveAfter, Nat.max_eq_left healthy, Nat.max_eq_left (healthy.trans peak)]

theorem append_step {timing : SysParams} {env : String → Nat}
    {front : List Event} {event : Event} {before middle after : CallMemory.State}
    (first : CallMemory.run timing env front before = some middle)
    (last : CallMemory.step timing env middle event = some after) :
    CallMemory.run timing env (front ++ [event]) before = some after := by
  rw [CallMemory.run_append, first]
  simp only [Option.bind_some, CallMemory.run, last]

theorem execute_events {timing : SysParams} {env : String → Nat}
    {actions : List Action} {events : List Event} {before after : CallMemory.State}
    (order : CallMemory.events env actions = events)
    (executed : CallMemory.run timing env events before = some after) :
    CallMemory.run timing env (CallMemory.events env actions) before = some after :=
  (congrArg (fun items ↦ CallMemory.run timing env items before) order).trans executed

#verify_clean full_scope
#verify_clean passive_step
#verify_clean append_step
#verify_clean execute_events
end FormalRV.QParamSpecSys.ClosedCallerAssembly
