import FormalRV.Examples.CompactGuardedFrames.LowerBounds
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Read the machine and both program bounds from each compiler output. The lower theorem
uses those exact machine values; universal upper admission remains a separate obligation.
-/
namespace FormalRV.Examples.CompactGuardedFrames.Specifications
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamSys.Parser
open Materialize SystemInstrumentTrace SystemInstrumentPaths SourceSSA
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace fast
sys_resource_expressions expressions from "FormalRV/Examples/CompactGuardedFrames/fast.sysprog"
sys_contract_fields machine "machine" from "FormalRV/Examples/CompactGuardedFrames/fast.sysprog"
end fast
namespace gates
sys_resource_expressions expressions from "FormalRV/Examples/CompactGuardedFrames/gates_one.sysprog"
sys_contract_fields machine "machine" from
  "FormalRV/Examples/CompactGuardedFrames/gates_one.sysprog"
end gates
namespace decoders
sys_resource_expressions expressions from
  "FormalRV/Examples/CompactGuardedFrames/decoder_one.sysprog"
sys_contract_fields machine "machine" from
  "FormalRV/Examples/CompactGuardedFrames/decoder_one.sysprog"
end decoders
namespace classical
sys_resource_expressions expressions from
  "FormalRV/Examples/CompactGuardedFrames/classical_four.sysprog"
sys_contract_fields machine "machine" from
  "FormalRV/Examples/CompactGuardedFrames/classical_four.sysprog"
end classical
namespace ancilla
sys_resource_expressions expressions from
  "FormalRV/Examples/CompactGuardedFrames/ancilla_one.sysprog"
sys_contract_fields machine "machine" from
  "FormalRV/Examples/CompactGuardedFrames/ancilla_one.sysprog"
end ancilla
namespace qubits
sys_resource_expressions expressions from
  "FormalRV/Examples/CompactGuardedFrames/qubits_three.sysprog"
sys_contract_fields machine "machine" from
  "FormalRV/Examples/CompactGuardedFrames/qubits_three.sysprog"
end qubits

def expressions (variant : Variant) := match variant with
  | .fast => fast.expressions | .gates => gates.expressions | .decoders => decoders.expressions
  | .classical => classical.expressions | .ancilla => ancilla.expressions
  | .qubits => qubits.expressions
def machine (variant : Variant) := match variant with
  | .fast => fast.machine | .gates => gates.machine | .decoders => decoders.machine
  | .classical => classical.machine | .ancilla => ancilla.machine | .qubits => qubits.machine
def fields (variant : Variant) (n : Nat) :=
  ParametricResourceSpec.evaluate (scope n) (expressions variant)
def timing : SysParams := ⟨1000, 200, 300, 1000, 1000, 700, 5000, 500⟩
def supply (variant : Variant) : MachineContract.Supply :=
  ⟨if variant = .qubits then 3 else 4, 0, if variant = .gates then 1 else 2,
    if variant = .decoders then 1 else 2, if variant = .classical then 4 else 8,
    4, if variant = .ancilla then 1 else 2⟩

theorem machine_bound (variant : Variant) :
    AuthoredResourceSpec.machineBinds (machine variant) (output variant) timing (supply variant) =
      true := by
  cases variant <;> decide +kernel

theorem written_bounds (variant : Variant) (n : Nat) :
    AuthoredResourceSpec.readBudget (fields variant n) = some ⟨4, period variant * n⟩ ∧
      DeclaredLowerBounds.readLower (fields variant n) = some ⟨2, 700 * n⟩ := by
  cases variant <;> exact ⟨rfl, rfl⟩

theorem written_lower (variant : Variant) (n : Nat) (trace : List Event)
    (permitted : SystemExecutionPaths.language (output variant).gadgets (globals n) 1
      (scope n) 0 (output variant).body trace)
    (ops : List SysOp) (exact : Reifies trace ops) {program : SysProg}
    (candidate : VerifiedResources.Certificate timing (scope 0) (supply variant) [] 2 program)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    AuthoredResourceSpec.machineBinds (machine variant) (output variant) timing (supply variant) =
      true ∧ DeclaredLowerBounds.readLower (fields variant n) = some ⟨2, 700 * n⟩ ∧
      2 ≤ candidate.ledger.peak ∧
        700 * n ≤ TextResourceAudit.completionNs timing (scope 0) candidate.ops := by
  obtain ⟨qubits, elapsed⟩ := LowerBounds.every_schedule variant n trace permitted ops exact
    candidate same
  refine ⟨machine_bound variant, (written_bounds variant n).2, qubits, ?_⟩
  have capacity : (supply variant).decoders ≤ 2 := by cases variant <;> decide +kernel
  have limit := elapsed.trans (Nat.mul_le_mul_right _ capacity)
  change 2 * n * 700 ≤ 2 * _ at limit
  omega

theorem path_ssa (variant : Variant) (n : Nat) (trace : List Event)
    (permitted : SystemExecutionPaths.language (output variant).gadgets (globals n) 1
      (scope n) 0 (output variant).body trace) :
    ∃ actual, Reifies trace actual ∧ WholeTraceSSA.check (scope 0) actual = true ∧
      (WholeTraceSSA.allocations (scope 0) actual).Nodup ∧
        (ProtocolSSA.writes (scope 0) actual).Nodup := by
  obtain ⟨actual, exact, _, accepted⟩ := SystemExecutionPaths.reified_path
    (output variant).gadgets (globals n) 1 (scope n) (scope 0) 0 (output variant).body
    (ops variant n) (source_ssa variant n).1 (source_ssa variant n).2 trace permitted
  exact ⟨actual, exact, accepted, WholeTraceSSA.all_allocations_unique accepted,
    WholeTraceSSA.all_records_unique accepted⟩

#verify_clean machine_bound
#verify_clean written_bounds
#verify_clean written_lower
#verify_clean path_ssa
end FormalRV.Examples.CompactGuardedFrames.Specifications
