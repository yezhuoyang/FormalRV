import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryParents
import FormalRV.QParamSpecSys.CallMemory.PrimitiveCallMemory
import FormalRV.QParamSpecSys.Composition.ExecutionOrder

/-! Reuse a saved guarded implementation as the receipt for its immediate primitive children.
The canonical lifetime derivation supplies event order, physical ledger and peak. The existing
service check supplies precisely the primitive reservations. This construction does not flatten
child calls: a separate source layout must prove that these children really are primitives.
-/
namespace FormalRV.QParamSpecSys.GuardedPrimitiveReceipt
open FormalRV.System.SysProg GuardedCallInterface GuardedBoundaryAssembly
open SystemInstrumentTrace
set_option autoImplicit false

theorem chronological_pairwise (env : String → Nat) (ops : List SysOp) (clock : Nat)
    (ordered : LifetimeInterleaving.chronological env ops clock) :
    (∀ op ∈ ops, clock ≤ op.startAt.toNs env) ∧
      ops.Pairwise (fun a b ↦ a.startAt.toNs env ≤ b.startAt.toNs env) := by
  induction ops generalizing clock with
  | nil => exact ⟨by simp, .nil⟩
  | cons head tail ih =>
      obtain ⟨lower, pairs⟩ := ih _ ordered.2
      refine ⟨?_, List.pairwise_cons.mpr ⟨lower, pairs⟩⟩
      intro op member
      rcases List.mem_cons.mp member with rfl | member
      · exact ordered.1
      · exact ordered.1.trans (lower op member)

theorem canonical_order {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Lifetimes.Ledger}
    (executed : Lifetimes.run timing env ops before = some after) :
    CallLifetimeContract.ordered env ops = ops := by
  rw [CallLifetimeContract.ordered, StableSort.byTime_eq]
  exact List.Pairwise.insertionSort_eq
    (chronological_pairwise env ops before.lastStart (ExecutionOrder.lifetime executed)).2

variable {timing : SysParams} {env : String → Nat}
  {extra : MachineContract.Axis → SysOp → Nat} {interface : Interface}
  {protocol : Protocol.State} {trace : List Event}

def children (saved : Implementation timing env extra interface protocol trace) :
    Block timing env extra trace where
  entries := saved.body.ops.map Entry.primitive
  reifies := by
    simpa [List.flatMap_map, Entry.group, PrimitiveServiceGroups.group] using saved.body.reifies

def receipt (saved : Implementation timing env extra interface protocol trace) :
    GuardedBoundaryParents.Receipt (children saved) saved where
  memory := {
    final := PrimitiveCallMemory.state saved.body.execution.memoryAfter
    executed := by
      simp only [Block.actions, children, List.map_map, Function.comp_def, Entry.action]
      rw [PrimitiveCallMemory.events_primitives, canonical_order saved.body.execution.lifetime]
      exact PrimitiveCallMemory.run saved.body.execution.lifetime
    uniqueInputs := by
      simpa only [Lifetimes.unique, decide_eq_true_eq] using borrowed_unique saved
    closed := rfl }
  peak := saved.body.execution.peakBound
  services := by
    have accepted := (PrimitiveServiceGroups.parent_eq timing env extra saved.body.ops
      interface.reservation).trans saved.services
    simpa only [Block.groups, children, List.map_map, Function.comp_def, Entry.group,
      PrimitiveServiceGroups.groups] using accepted
  contained := by
    simpa only [GuardedBoundaryParents.inside, children, List.all_map,
      GuardedBoundaryParents.footprint] using saved.footprint
  returned := List.Perm.refl _

#verify_clean chronological_pairwise
#verify_clean canonical_order
#verify_clean children
#verify_clean receipt
end FormalRV.QParamSpecSys.GuardedPrimitiveReceipt
