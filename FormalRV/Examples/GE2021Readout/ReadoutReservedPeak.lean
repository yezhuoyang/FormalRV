import FormalRV.Examples.GE2021Readout.ReadoutReservedMemory
import FormalRV.Examples.GE2021Readout.ReadoutFile
import FormalRV.QParamSpecSys.CallLeases.CallMemoryPeakAssembly
import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryPeak

/-! The actual small-readout reservation execution reaches 2,871 qubits. One active-phase
witness suffices; generic composition carries it through cleanup and the complete caller loop.
This proves the reserved-peak comparison needed by the local contract, not a universal physical
qubit lower bound for alternative schedules. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutReservedPeak
open FormalRV.System.SysProg QParamSpecSys Materialize
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem active_peak {before after : CallMemory.State}
    (incoming : Boundary (CallerPrefixInstances.outputs 0) 267840 2871 before)
    (ran : CallMemory.run Input.timing Input.program.env
      (CallMemory.events Input.program.env (CallerMemoryPhases.active 0)) before = some after) :
    2871 ≤ after.peak := by
  have caller := incoming
  rw [CallerMemoryPhases.ports 0 (by decide)] at caller
  obtain ⟨reference, same, ready⟩ := CallMemoryPortTransport.align caller
  have patch : ActiveExtractionSource.data
      (envOf (ReadoutServices.locals 0 ++ Input.program.witness))+729 ≤ 2187 := by
    change CallerSurgery.data (CallerPrefixInstances.values 0)+729 ≤ 2187
    rw [(CallerPrefixInstances.coordinates 0 (by decide)).1]
    decide
  have separate : 0+55 ≤ ActiveExtractionSource.ancilla
      (envOf (ReadoutServices.locals 0 ++ Input.program.witness)) := by
    change 0+55 ≤ CallerPreparation.ancilla (CallerPrefixInstances.values 0)+55
    rw [(CallerPrefixInstances.coordinates 0 (by decide)).2.1]
  obtain ⟨final, original, _⟩ := ActiveExtractionMemory.run_actions Input.program.witness
    (ReadoutServices.locals 0) 0 2187 0 55 2871 reference ready patch separate (by decide)
  have high := ClosedCallMemoryPeak.run_peak Input.timing Input.program.env
    (ActiveExtractionMemory.summaries Input.program.witness (ReadoutServices.locals 0) 0)
    ready (ActiveExtractionMemory.scopes _ _ _ _ _ _ patch separate)
    (by change 267840 ≤ 267840; rfl)
    (by intro i; change 267840+i*353800 < 267840+i*353800+353800; omega)
    (ActiveExtractionMemory.ordered _ _ _)
    (by intro i; change (ExtractionLoopMemory.inputs 2187 0 55).length+629 ≤ 2871
        rw [ExtractionLoopMemory.input_count]) 26 original
  change (ExtractionLoopMemory.inputs 2187 0 55).length+629 ≤ final.peak at high
  rw [ExtractionLoopMemory.input_count] at high
  obtain ⟨actual, executed, related⟩ := CallMemoryPortTransport.run same original
  have projected := ActiveExtractionMemory.projected Input.program.witness (ReadoutServices.locals 0) 0
  change CallerMemoryPhases.active 0 = _ at projected
  rw [projected] at ran
  have unique := Option.some.inj (ran.symm.trans executed)
  rw [unique, related.peak]
  exact high

theorem iteration_peak {before after : CallMemory.State}
    (incoming : Boundary CallerPrefixInstances.resident 0 2871 before)
    (healthy : Coherent before)
    (ran : CallMemory.run Input.timing Input.program.env
      (CallMemory.events Input.program.env (CallerMemoryExecution.actions 0)) before = some after) :
    2871 ≤ after.peak := by
  have result := CallMemoryPeakAssembly.iterations_peak
    (CallerMemoryExecution.phase 0) (CallerMemoryExecution.ports 0) (CallerMemoryExecution.time 0)
    2871 5 1 2871 (CallerMemoryExecution.ordered 0 (by decide))
    (fun k _ ↦ CallerMemoryExecution.room 0 k (by decide))
    (fun k legal ↦ CallerMemoryExecution.local_rule 0 k (by decide) legal) (by decide)
    (by
      intro start finish entry _ executed
      exact active_peak entry executed)
  obtain ⟨final, executed, _, high⟩ := result before ⟨incoming, healthy⟩
  have unique := Option.some.inj (ran.symm.trans executed)
  rw [unique]
  exact high

theorem lower : 2871 ≤ ReadoutReservedMemory.certificate.final.peak := by
  have result := CallMemoryPeakAssembly.iterations_peak CallerMemoryExecution.actions
    (fun _ ↦ CallerPrefixInstances.resident) ReadoutServices.epoch 2871 3 0 2871
    (fun _ _ order ↦ Nat.mul_le_mul_right 38929315 order)
    (by intro i _; simp [CallerPrefixInstances.resident, VerifiedResources.dataInputs])
    (by intro i legal; rw [ReadoutReservedMemory.next_epoch]
        exact CallerMemoryExecution.from_caller i legal) (by decide)
    (by intro start finish entry healthy executed; exact iteration_peak entry healthy executed)
  obtain ⟨final, executed, _, high⟩ := result (CallMemory.initial CallerPrefixInstances.resident)
    ⟨Boundary.of_closed (CallMemoryClosedFamily.initial_closed _ _
      (by simp [CallerPrefixInstances.resident, VerifiedResources.dataInputs])),
      PrimitiveCallMemoryPorts.initial _⟩
  have original := ReadoutReservedMemory.certificate.executed
  conv at original => lhs; arg 3; arg 2; rw [CallerMemorySource.root]
  have unique := Option.some.inj (original.symm.trans executed)
  rw [unique]
  exact high

theorem exact_peak : ReadoutReservedMemory.certificate.final.peak = 2871 :=
  Nat.le_antisymm ReadoutReservedMemory.bounds.2 lower

theorem physical_fits_reservation : ReadoutFile.physical.ledger.peak ≤
    ReadoutReservedMemory.certificate.final.peak := by
  rw [exact_peak]
  exact ReadoutFile.physical_bounds.2.1

#verify_clean active_peak
#verify_clean iteration_peak
#verify_clean lower
#verify_clean exact_peak
#verify_clean physical_fits_reservation
end FormalRV.Examples.GE2021Readout.ReadoutReservedPeak
