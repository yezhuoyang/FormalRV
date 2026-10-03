import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25Memory
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25EventOrder
import FormalRV.QParamSpecSys.LifetimePassiveSuffix
import FormalRV.QParamSpecSys.PrimitiveCallMemoryConverse

/-! Recover the extraction region's exact memory execution from the saved full component proof.
The following decoder remains in the full source and service proofs; it has no quantum footprint.
This module uses the original 625 input leases. Transport to the local borrowed-input ordering
and the named opaque gadget contract are separate obligations. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25LocalMemory
open FormalRV.System.SysProg FormalRV.QParamSpecSys Surface25Completion
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def bodyOps := Surface25Trace.ops.take 5208
sys_trace tailOps := some (Surface25Trace.ops.drop 5208)

theorem tail_exact : Surface25Trace.ops.drop 5208 = tailOps := by rfl

theorem partition : Surface25Trace.ops = bodyOps ++ tailOps := by
  rw [← tail_exact]
  exact (List.take_append_drop 5208 Surface25Trace.ops).symm

theorem tail_empty : ∀ op ∈ tailOps, LifetimePassiveSuffix.emptyFootprint program.env op := by
  have checked : tailOps.all
      (fun op ↦ decide (LifetimePassiveSuffix.emptyFootprint program.env op)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem full_lifetime : Lifetimes.run timing program.env Surface25Trace.ops
    (Lifetimes.initial Surface25Memory.inputs) = some Surface25Memory.memory.final.outside := by
  have ran := Surface25Memory.memory.executed
  change CallMemory.run timing program.env
    (CallMemory.events program.env (Surface25Trace.ops.map CallMemory.Action.primitive))
    (CallMemory.initial Surface25Memory.inputs) = some Surface25Memory.memory.final at ran
  rw [Surface25EventOrder.exact] at ran
  exact ((PrimitiveCallMemory.run_iff timing program.env Surface25Trace.ops
    (Lifetimes.initial Surface25Memory.inputs) Surface25Memory.memory.final).mp ran).1

def ledger : Lifetimes.Ledger :=
  { Surface25Memory.memory.final.outside with
    lastStart := LifetimePassiveSuffix.clockAfter program.env bodyOps 0 }

theorem executed : Lifetimes.run timing program.env bodyOps
    (Lifetimes.initial Surface25Memory.inputs) = some ledger := by
  apply LifetimePassiveSuffix.recover_prefix (rest := tailOps)
    (Lifetimes.initial_live_le_peak _) tail_empty
  rw [← partition]
  exact full_lifetime

theorem events : CallMemory.events program.env (bodyOps.map CallMemory.Action.primitive) =
    bodyOps.map CallMemory.Event.primitive := by
  apply CallEventOrder.primitive_canonical
  decide +kernel

def memory : CallMemory.Certificate timing program.env
    (bodyOps.map CallMemory.Action.primitive) Surface25Memory.inputs :=
  PrimitiveCallMemory.certificate events executed Surface25Memory.memory.uniqueInputs

theorem exact_peak : memory.final.peak = 1133 := by
  change Surface25Memory.memory.final.outside.peak = 1133
  rw [← PrimitiveCallMemory.peak_eq Surface25Memory.memory]
  exact Surface25Memory.exact_peak

theorem exact_returns : memory.final.outside.live.map Lifetimes.Lease.key =
    Surface25Memory.inputs := Surface25Memory.exact_returns

#verify_clean tail_exact
#verify_clean partition
#verify_clean tail_empty
#verify_clean full_lifetime
#verify_clean executed
#verify_clean events
#verify_clean memory
#verify_clean exact_peak
#verify_clean exact_returns
end FormalRV.Audit.SystemPaperInputs.Surface25LocalMemory
