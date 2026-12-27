import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveLowering
import FormalRV.Compile.Lowering.Scoped.Placed.PlacedControlReplay

/-!
# Placed allocation readiness through recursive choices

Actual placed bands remain separated through both statically reserved parameter-choice arms. This module
proves readiness after the second arm (`second_ready`), at the join (`join_ready`) and for the whole recursive
lowering (`ready`); `transport` shows that environment transport changes administrative names without changing
any reservation endpoint.
-/

namespace FormalRV.Compile.PlacedRecursiveAllocation

open ScopedSequenceRecords (State)
open ScopedRecursiveLowering (Lowered)

variable {before left right : State}

theorem second_ready
    (ready : PlacedAllocation.Ready env base above left.position.bindings)
    (shape : left.position.bindings.ports = newer ++ before.position.bindings.ports)
    (fresh : above < depth) :
    PlacedAllocation.Ready env base above
      (ScopedChoiceContext.secondEntry before left).position.bindings :=
  ⟨(ScopedChoiceContext.second_allocated (ready.allocated fresh) shape).covered,
    ready.separated, ready.room⟩

theorem join_ready
    (ready : PlacedAllocation.Ready env base above right.position.bindings)
    (shape : right.position.bindings.ports = newer ++ before.position.bindings.ports)
    (fresh : above < depth) :
    PlacedAllocation.Ready env base above
      (ScopedChoiceContext.join before left right).position.bindings :=
  ⟨(ScopedChoiceContext.allocated (ready.allocated fresh) shape).covered,
    ready.separated, ready.room⟩

theorem ready (d : Lowered cfg depth serial before source output)
    (valid : PlacedAllocation.Ready env base above before.position.bindings)
    (fresh : above < depth) :
    PlacedAllocation.Ready env base above output.after.position.bindings := by
  induction d with
  | basic body => exact PlacedControlReplay.control_ready body valid fresh
  | embed indexed body ih => exact ih valid fresh
  | seq a b ia ib => exact ib (ia valid fresh) fresh
  | guard indexed selected body ih | familyGuard scope indexed selected body ih =>
      obtain ⟨_, shape⟩ := body.ports
      exact PlacedControlReplay.guard_ready (ih valid fresh) shape fresh
  | choice indexed a b ia ib =>
      obtain ⟨_, leftShape⟩ := a.ports
      obtain ⟨_, rightShape⟩ := b.ports
      exact join_ready (ib (second_ready (ia valid fresh) leftShape fresh) fresh) rightShape fresh

theorem transport (same : EnvironmentTransport.Equivalent a b)
    (valid : PlacedAllocation.Ready a base above state) :
    PlacedAllocation.Ready b base above state := by
  refine ⟨?_, ?_, ?_⟩
  · intro source patch depth member
    obtain ⟨r, member, origin, lo, hi⟩ := valid.covered source patch depth member
    exact ⟨r, member, origin, by simpa only [same.eval] using! lo,
      by simpa only [same.eval] using! hi⟩
  · intro r hr s hs different
    simpa only [same.band] using! valid.separated r hr s hs different
  · intro r member
    simpa only [same.eval] using! valid.room r member

#verify_clean second_ready
#verify_clean join_ready
#verify_clean ready
#verify_clean transport

end FormalRV.Compile.PlacedRecursiveAllocation
