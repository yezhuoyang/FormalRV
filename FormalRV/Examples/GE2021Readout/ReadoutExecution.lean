import FormalRV.Examples.GE2021Readout.CallerLoopRecords
import FormalRV.QParamSpecSys.Composition.ExecutionLoopInvariant

/-! Execute the complete actual readout loop by its indexed call contract. Intermediate
states are constructed by induction; histories and historical peaks are never reset. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutExecution
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource Lifetimes
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def body (i : Nat) := ReadoutAssembly.iterationOps Input.program.witness
  (ReadoutServices.locals i) (ReadoutServices.epoch i)
def Invariant (i : Nat) (memory : Ledger) (history : Protocol.State) : Prop :=
  ReadyPortExecution.Boundary CallerPrefixInstances.resident (ReadoutServices.epoch i) 2871
    memory history ∧ Protocol.complete history = true ∧
    (∀ record ∈ history.records, CallerLoopRecords.Good i record.key) ∧
    (∀ record ∈ history.records, record.readyAt ≤ ReadoutServices.epoch i)

theorem next_time (i : Nat) (legal : i < 3) :
    CallerFinalizationGeometry.endAt i ≤ ReadoutServices.epoch (i+1) := by
  interval_cases i <;> decide +kernel

theorem step (i : Nat) (legal : i < 3) (memory : Ledger) (history : Protocol.State)
    (before : Invariant i memory history) :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env (body i)
        memory history 2871, Invariant (i+1) result.memoryAfter result.protocolAfter := by
  have older : ∀ record ∈ history.records,
      ActivePrefixHistory.Below (CallerMaintenanceGeometry.syndrome i 0) record.key := by
    intro record member
    exact Or.inr (before.2.2.1 record member).1
  have bounded : ∀ record ∈ history.records,
      record.key.1 = .c → record.key.2 < CallerFinalizationGeometry.output i := by
    intro record member _
    have prior := (before.2.2.1 record member).1
    unfold CallerFinalizationGeometry.output CallerMaintenanceGeometry.syndrome at *
    omega
  obtain ⟨result, ready, _, complete, deadline⟩ := CallerClosedIteration.from_caller i legal
    before.1 (CallerLoopRecords.fresh i legal before.2.2.1) older before.2.2.2 before.2.1 bounded
  exact ⟨result, ready.later (next_time i legal), complete,
    CallerLoopRecords.preserved i legal result.protocol before.2.2.1,
    fun record member ↦ (deadline record member).trans (next_time i legal)⟩

theorem root_operations : ReadoutAssembly.rootOps = (List.range 3).flatMap body := by
  unfold ReadoutAssembly.rootOps ReadoutAssembly.operations
  dsimp only
  rw [ReadoutAssembly.root_coordinates.2.1, ReadoutAssembly.root_coordinates.2.2]
  simp only [Nat.zero_add]
  rfl

/-- A concrete whole-loop execution, with closed output and globally unique record writes. -/
theorem execution :
    ∃ result : ExecutionComposition.Certificate Input.timing program.env ReadoutAssembly.rootOps
        (initial (VerifiedResources.dataInputs 2187)) (Protocol.initial []) 2871,
      ReadyPortExecution.Boundary (VerifiedResources.dataInputs 2187) 116787945 2871
        result.memoryAfter result.protocolAfter ∧
      VerifiedResources.closed result.memoryAfter = true ∧
      Protocol.complete result.protocolAfter = true ∧
      (ProtocolSSA.writes program.env ReadoutAssembly.rootOps).Nodup := by
  have room : CallerPrefixInstances.resident.length ≤ 2871 := by
    simp [CallerPrefixInstances.resident, VerifiedResources.dataInputs]
  have ready := ReadyPortExecution.Boundary.of_ready
    (ClosedExecutionEpoch.initial_boundary CallerPrefixInstances.resident 2871 room).readyOnly
  have entry : Invariant 0 (initial CallerPrefixInstances.resident) (Protocol.initial []) :=
    ⟨ready, rfl, by simp [Protocol.initial], by simp [Protocol.initial]⟩
  obtain ⟨result, returned⟩ := ExecutionLoopInvariant.run body Invariant entry ready.ready.peak step
  have closed : VerifiedResources.closed result.memoryAfter = true := by
    apply ReadyReleaseExecution.closed returned.1.ports
    intro key member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rfl
  rw [root_operations]
  exact ⟨result, returned.1, closed, returned.2.1,
    ProtocolSSA.all_writes_unique result.protocol (by simp [Protocol.initial])⟩

#verify_clean next_time
#verify_clean step
#verify_clean root_operations
#verify_clean execution
end FormalRV.Examples.GE2021Readout.ReadoutExecution
