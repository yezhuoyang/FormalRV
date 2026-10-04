import FormalRV.Examples.GuardedNamedPorts.RegistryResources
import FormalRV.QParamSpecSys.Guarded.GuardedNamedClock
import FormalRV.QParamSpecSys.Closed.ClockInstructionInvariants

/-! Reuse saved local proofs for every later epoch on the two authored machines. Two actual
delayed files also bind the shifted call to the ordinary source planner. This module proves
local call reuse, source assembly, and invariant lower-bound domains; root admission and
recursively shifted child receipts are not inferred from a local implementation alone.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Clock

open List FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly
open GuardedCallInterface Opaque
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

sys_def epochFast from "FormalRV/Examples/GuardedNamedPorts/epoch_fast.sysprog"
sys_def epochSlow from "FormalRV/Examples/GuardedNamedPorts/epoch_slow.sysprog"
sys_contract_fields epochFastMachine "machine"
  from "FormalRV/Examples/GuardedNamedPorts/epoch_fast.sysprog"
sys_contract_fields epochSlowMachine "machine"
  from "FormalRV/Examples/GuardedNamedPorts/epoch_slow.sysprog"
sys_resource_expressions epochFastFields
  from "FormalRV/Examples/GuardedNamedPorts/epoch_fast.sysprog"
sys_resource_expressions epochSlowFields
  from "FormalRV/Examples/GuardedNamedPorts/epoch_slow.sysprog"

def epoch (slow : Bool) : Nat := if slow then 10003 else 137
def epochFile (slow : Bool) := if slow then epochSlow else epochFast
def epochFields (slow : Bool) := if slow then epochSlowFields else epochFastFields

theorem written_inputs (slow : Bool) :
    (epochFile slow).gadgets = (file slow).gadgets ∧
    (epochFile slow).witness = (file slow).witness ∧
    AuthoredResourceSpec.machineBinds (if slow then epochSlowMachine else epochFastMachine)
      (epochFile slow) (timing slow) (supply slow) = true ∧
    AuthoredResourceSpec.readBudget
      (ParametricResourceSpec.evaluate (env slow) (epochFields slow)) =
        some ⟨4, upperNs slow + epoch slow⟩ ∧
    DeclaredLowerBounds.readLower
      (ParametricResourceSpec.evaluate (env slow) (epochFields slow)) =
        some ⟨4, (timing slow).decoderLatencyNs⟩ := by
  cases slow <;> decide +kernel

theorem saved_local (slow : Bool) : ∀ trace, (parent slow).allowed trace →
    ∃ protocol, ∃ impl : Implementation (timing slow) (env slow)
      (VerifiedResources.factoryDemand []) (parent slow).inferred.interface protocol trace,
        impl.summary.outputs.length = (parent slow).returned := by
  intro trace allowed
  obtain ⟨protocol, impl, returned, _⟩ := Registry.saved_family slow trace allowed
  exact ⟨protocol, impl, returned⟩

theorem every_epoch (slow : Bool) (delta : Nat) :
    ∀ trace, (GuardedNamedClock.shift (parent slow) delta).allowed trace →
      ∃ protocol, ∃ impl : Implementation (timing slow) (env slow)
        (VerifiedResources.factoryDemand [])
        (GuardedNamedClock.shift (parent slow) delta).inferred.interface protocol trace,
          impl.summary.outputs.length = (parent slow).returned :=
  GuardedNamedClock.family (parent slow) (saved_local slow) delta

def callee (slow : Bool) (delta : Nat) : Callee (timing slow) (env slow)
    (VerifiedResources.factoryDemand [])
    (GuardedNamedBoundary.callLanguages (file slow).gadgets (file slow).witness 1
      "batch" [1, 0, 2] (startNs slow + delta)) := by
  simpa only [SourceCompletion.start, Time.toNs, nexpr_eval,
    List.map_cons, List.map_nil, Nat.add_comm] using
    GuardedNamedBoundary.named_call (GuardedNamedClock.shift (parent slow) delta)
      (every_epoch slow delta)

def resolver (slow : Bool) (delta : Nat) : GuardedBoundarySource.Calls (timing slow) (env slow)
    (VerifiedResources.factoryDemand [])
    (GuardedNamedBoundary.callLanguages (file slow).gadgets (file slow).witness 1) :=
  fun name args start ↦ if accepted : name = "batch" ∧ args = [1, 0, 2] ∧
      start = startNs slow + delta then
    some (by obtain ⟨rfl, rfl, rfl⟩ := accepted; exact callee slow delta)
  else none

def sourcePlan (slow : Bool) := (GuardedBoundarySource.build (resolver slow (epoch slow))
  (file slow).witness 0 (epochFile slow).body).get (by cases slow <;> decide +kernel)

theorem actual_source_assembly (slow : Bool) : Contract (timing slow) (env slow)
    (VerifiedResources.factoryDemand [])
    (SystemExecutionPaths.language (epochFile slow).gadgets (epochFile slow).witness 2
      (envOf (epochFile slow).witness) 0 (epochFile slow).body) := by
  rw [(written_inputs slow).1, (written_inputs slow).2.1]
  exact GuardedNamedBoundary.actual_source (sourcePlan slow)

theorem fixed_interface (slow a b : Bool) (delta : Nat) :
    (GuardedCallClock.implementation delta (implementation slow a b)).summary.borrowed =
      [(.data, 1), (.data, 2)] ∧
    (GuardedCallClock.implementation delta (implementation slow a b)).summary.privateSlots =
      (implementation slow a b).summary.privateSlots ∧
    (GuardedCallClock.implementation delta (implementation slow a b)).group.reservation.profile =
      (implementation slow a b).group.reservation.profile := by
  have preserved := GuardedCallClock.unchanged_resources delta (implementation slow a b)
  refine ⟨preserved.1.trans ?_, preserved.2.2.1, preserved.2.2.2.1⟩
  exact (skipped_ports_remain_borrowed slow).2

theorem ssa_at_every_epoch (slow : Bool) (trace : List Event) (delta : Nat)
    (allowed : SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2
      (env slow) delta (file slow).body trace) :
    ∃ raw, Reifies trace raw ∧ WholeTraceSSA.check (env slow) raw = true := by
  rw [show delta = 0 + delta from (Nat.zero_add delta).symm,
    SystemPathClock.language_shift] at allowed
  obtain ⟨original, permitted, rfl⟩ := allowed
  obtain ⟨raw, reified, _, checked⟩ := all_source_paths_ssa slow original permitted
  exact ⟨raw.map (ClockTranslation.operation (env slow) delta),
    SystemPathClock.reifies_shift reified (env slow) delta,
    by rwa [ClockInstructionInvariants.ssa]⟩

theorem lower_bound_unchanged (slow a b : Bool) (delta : Nat) (body : SysProg)
    (candidate : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 4 body)
    (same : ProgramResourceBounds.SameInstructions
      ((ops slow a b).map (ClockTranslation.operation (env slow) delta)) candidate.ops) :
    4 ≤ candidate.ledger.peak ∧ (timing slow).decoderLatencyNs ≤
      TextResourceAudit.completionNs (timing slow) (env slow) candidate.ops :=
  (lowerEvidence slow a b).every_schedule candidate
    ((ClockInstructionInvariants.same_instructions _ _ _ _).mp same)

#verify_clean written_inputs
#verify_clean every_epoch
#verify_clean callee
#verify_clean sourcePlan
#verify_clean actual_source_assembly
#verify_clean fixed_interface
#verify_clean ssa_at_every_epoch
#verify_clean lower_bound_unchanged

end FormalRV.Examples.GuardedNamedPorts.Clock
