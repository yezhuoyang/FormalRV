import FormalRV.Examples.GuardedNamedPorts.HierarchyResources
import FormalRV.QParamSpecSys.Guarded.GuardedRecursiveRegistry

/-! Reuse the saved recursive batch proof from a new caller loop scope on two machines.
The source planner and canonical audit resolve the actual arguments (i-2, 0, i-1) at i=3.
No local implementation, child receipt or physical resource run is reconstructed by lookup.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Registry
open List FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly
open Opaque Hierarchy
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

sys_def scopedFast from "FormalRV/Examples/GuardedNamedPorts/scoped_fast.sysprog"
sys_def scopedSlow from "FormalRV/Examples/GuardedNamedPorts/scoped_slow.sysprog"
sys_contract_fields scopedFastMachine "machine"
  from "FormalRV/Examples/GuardedNamedPorts/scoped_fast.sysprog"
sys_contract_fields scopedSlowMachine "machine"
  from "FormalRV/Examples/GuardedNamedPorts/scoped_slow.sysprog"
sys_resource_expressions scopedFastFields
  from "FormalRV/Examples/GuardedNamedPorts/scoped_fast.sysprog"
sys_resource_expressions scopedSlowFields
  from "FormalRV/Examples/GuardedNamedPorts/scoped_slow.sysprog"

def scopedFile (slow : Bool) := if slow then scopedSlow else scopedFast
def scopedFields (slow : Bool) := if slow then scopedSlowFields else scopedFastFields

theorem shared_inputs (slow : Bool) :
    (scopedFile slow).gadgets = (file slow).gadgets ∧
    (scopedFile slow).witness = (file slow).witness ∧ scopedFields slow = fields slow := by
  cases slow <;> decide +kernel

theorem written_inputs (slow : Bool) :
    AuthoredResourceSpec.machineBinds (if slow then scopedSlowMachine else scopedFastMachine)
      (scopedFile slow) (timing slow) (supply slow) = true ∧
    AuthoredResourceSpec.readBudget
      (ParametricResourceSpec.evaluate (env slow) (scopedFields slow)) = some ⟨4, upperNs slow⟩ ∧
    DeclaredLowerBounds.readLower
      (ParametricResourceSpec.evaluate (env slow) (scopedFields slow)) =
        some ⟨4, (timing slow).decoderLatencyNs⟩ := by
  cases slow <;> decide +kernel

theorem saved_family (slow : Bool) : GuardedNamedTransport.Family (timing := timing slow)
    (extra := VerifiedResources.factoryDemand []) (parent slow) := by
  intro trace allowed
  obtain ⟨a, b, rfl⟩ := Assembly.parent_choices slow trace allowed
  refine ⟨entryProtocol slow, implementation slow a b,
    by cases slow <;> cases a <;> cases b <;> decide +kernel,
    parentChildren slow a b, ?_, ⟨parentReceipt slow a b⟩⟩
  simpa only [SourceCompletion.start, Time.toNs, nexpr_eval, Nat.zero_add]
    using parent_source slow a b

def entry (slow : Bool) := GuardedRecursiveRegistry.Entry.ofFamily (parent slow) (saved_family slow)

def assembled (slow : Bool) := (GuardedRecursiveRegistry.assemble [entry slow] [] 0
  (scopedFile slow).body).get (by cases slow <;> decide +kernel)

theorem automatic_hierarchy (slow : Bool) :
    GuardedBoundaryHierarchy.Contract (timing slow) (scopedFile slow).gadgets
      (scopedFile slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 2 [] 0 (scopedFile slow).body := by
  simpa only [(shared_inputs slow).1, (shared_inputs slow).2.1] using (assembled slow).hierarchy

theorem same_language (slow : Bool) :
    SystemExecutionPaths.language (scopedFile slow).gadgets (scopedFile slow).witness 2
      (envOf (scopedFile slow).witness) 0 (scopedFile slow).body =
    SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2
      (env slow) 0 (file slow).body := by
  rw [(shared_inputs slow).1, (shared_inputs slow).2.1]
  cases slow
  all_goals
    funext trace
    apply propext
    constructor
    · rintro ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, tail, rfl⟩, rfl⟩, rfl⟩
      rcases tail with ⟨chosen, _, permitted, rfl, rfl⟩
      exact ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, permitted, rfl⟩, rfl⟩, by simp [env]⟩
    · rintro ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, permitted, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl,
        ⟨_, [], permitted, rfl, rfl⟩, rfl⟩, rfl⟩, by simp [env]⟩

theorem skipped_inhabited (slow : Bool) :
    SystemExecutionPaths.language (scopedFile slow).gadgets (scopedFile slow).witness 2
      (envOf (scopedFile slow).witness) 0 (scopedFile slow).body (events slow false false) := by
  rw [same_language]
  exact skipped_source_path slow

theorem equivalent_time_unit (slow : Bool) :
    GuardedBoundaryHierarchy.Contract (timing slow) (file slow).gadgets (file slow).witness
      (specs slow) (VerifiedResources.factoryDemand []) 2 [] (startNs slow - 2000)
      (.call "batch" [.lit 1, .lit 0, .lit 2] ⟨.lit 2, .us⟩) :=
  (entry slow).contract [] (startNs slow - 2000) "batch" [.lit 1, .lit 0, .lit 2]
    ⟨.lit 2, .us⟩ (by cases slow <;> decide +kernel) (by cases slow <;> decide +kernel)

theorem missing_changed_or_unbound_refused (slow : Bool) :
    (GuardedRecursiveRegistry.assemble (timing := timing slow) (gadgets := (file slow).gadgets)
      (globals := (file slow).witness) (specs := specs slow)
      (extra := VerifiedResources.factoryDemand []) (fuel := 1) [] [] 0
      (scopedFile slow).body).isNone = true ∧
    (GuardedRecursiveRegistry.calls [entry slow] "batch" [2, 0, 2] (startNs slow)).isNone = true ∧
    (GuardedRecursiveRegistry.calls [entry slow] "batch" [1, 0, 2]
      (startNs slow + 1)).isNone = true ∧
    (GuardedRecursiveRegistry.assemble [entry slow] [] 0
      (.call "batch" [.lit 1, .var "missing", .lit 2] ⟨.lit (startNs slow), .ns⟩)).isNone = true :=
  by cases slow <;> decide +kernel

#verify_clean shared_inputs
#verify_clean written_inputs
#verify_clean saved_family
#verify_clean entry
#verify_clean assembled
#verify_clean automatic_hierarchy
#verify_clean same_language
#verify_clean skipped_inhabited
#verify_clean equivalent_time_unit
#verify_clean missing_changed_or_unbound_refused
end FormalRV.Examples.GuardedNamedPorts.Registry

