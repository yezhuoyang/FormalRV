import FormalRV.QParamSpecSys.CallMemory.ClosedCallerSuffix

/-! Append a quantum-passive primitive to a saved opaque caller certificate. The rule
retains the caller's memory, checks canonical event ordering, and performs only the new
transition. Protocol execution and service admission remain separate obligations. -/
namespace FormalRV.QParamSpecSys.ClosedCallerPrimitiveSuffix
open FormalRV.System.SysProg CallMemory CallMemoryIterations
set_option autoImplicit false

theorem ordered_events (env : String → Nat) (actions : List Action)
    (ordered : (indexed 0 actions).Pairwise (before env)) :
    events env actions = indexed 0 actions := sorted_identity env _ ordered

theorem append_events (env : String → Nat) (actions : List Action) (op : SysOp)
    (ordered : (indexed 0 actions).Pairwise (before env))
    (later : ∀ event ∈ indexed 0 actions, before env event (.primitive op)) :
    events env (actions ++ [.primitive op]) = events env actions ++ [.primitive op] := by
  have tail : indexed (0 + actions.length) [.primitive op] = [.primitive op] := by
    simp [indexed, List.zipIdx_cons]
  rw [ordered_events env _ (by
    rw [indexed_append, tail, List.pairwise_append]
    refine ⟨ordered, List.pairwise_singleton _ _, ?_⟩
    intro a member b last
    obtain rfl := List.mem_singleton.mp last
    exact later a member), indexed_append, tail, ordered_events env actions ordered]

def certificate {timing : SysParams} {env : String → Nat}
    {actions : List Action} {inputs : List Lifetimes.Key}
    (saved : Certificate timing env actions inputs) (op : SysOp)
    (ordered : (indexed 0 actions).Pairwise (before env))
    (afterEvents : ∀ event ∈ indexed 0 actions, before env event (.primitive op))
    (healthy : ClosedCallerSuffix.Healthy saved.final)
    (empty : LifetimePassiveSuffix.emptyFootprint env op)
    (shape : Lifetimes.shapeOK env op = true)
    (later : saved.final.outside.lastStart ≤ op.startAt.toNs env)
    (duration : (match op.kind with
      | .releaseAncilla _ => true | _ => decide (0 < opHoldNsAt timing env op.kind)) = true) :
    Certificate timing env (actions ++ [.primitive op]) inputs where
  final := ClosedCallerAssembly.passiveAfter env saved.final op
  executed := by
    rw [append_events env actions op ordered afterEvents]
    exact ClosedCallerAssembly.append_step saved.executed
      (ClosedCallerAssembly.passive_step saved.closed healthy.1 healthy.2 empty shape later duration)
  uniqueInputs := saved.uniqueInputs
  closed := saved.closed

theorem peak {timing : SysParams} {env : String → Nat}
    {actions : List Action} {inputs : List Lifetimes.Key}
    (saved : Certificate timing env actions inputs) (op : SysOp)
    (ordered : (indexed 0 actions).Pairwise (before env))
    (afterEvents : ∀ event ∈ indexed 0 actions, before env event (.primitive op))
    (healthy : ClosedCallerSuffix.Healthy saved.final)
    (empty : LifetimePassiveSuffix.emptyFootprint env op)
    (shape : Lifetimes.shapeOK env op = true)
    (later : saved.final.outside.lastStart ≤ op.startAt.toNs env)
    (duration : (match op.kind with
      | .releaseAncilla _ => true | _ => decide (0 < opHoldNsAt timing env op.kind)) = true) :
    (certificate saved op ordered afterEvents healthy empty shape later duration).final.peak =
      saved.final.peak := rfl

#verify_clean ordered_events
#verify_clean append_events
#verify_clean certificate
#verify_clean peak
end FormalRV.QParamSpecSys.ClosedCallerPrimitiveSuffix
