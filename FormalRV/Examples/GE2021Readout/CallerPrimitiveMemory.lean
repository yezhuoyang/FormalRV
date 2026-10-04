import FormalRV.Examples.GE2021Readout.CallerFinalizationLifetime
import FormalRV.QParamSpecSys.CallLeases.PrimitiveCallMemoryPorts
import FormalRV.QParamSpecSys.SourceAssembly.ClosedOperationEnvironment

/-! The actual caller preparation/surgery and cleanup phases, joined to the canonical
opaque-memory interpreter. Existing physical proofs supply their execution; the actual heap
and both peaks are retained. No extraction call is replaced by a primitive trace here. -/
namespace FormalRV.Examples.GE2021Readout.CallerPrimitiveMemory
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource Lifetimes
open CallMemoryPortTransport PrimitiveCallMemoryPorts
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def preparationOps (globals locals : Bindings) (epoch : Nat) :=
  PreparationSource.operations globals locals epoch ++ SurgeryExpansion.operations globals locals epoch

def physical := PreparationSource.localOps ++
  (SurgeryIterations.operations 27).map (ClockTranslation.operation program.env 3240)

theorem saved_normalized : NormalizedExecution.operations program.env
    (PreparationSurgeryResources.sourceOps 0) = physical := by
  have normalized := PreparationSurgeryResources.normalized 0
  rw [show SurgerySource.env = program.env from rfl] at normalized
  rw [normalized]
  have zero : PreparationSource.localOps.map (ClockTranslation.operation program.env 0) =
      PreparationSource.localOps := by decide +kernel
  simp only [PreparationSurgeryResources.physical, show SurgerySource.env = program.env from rfl,
    Nat.zero_add, zero, physical]

noncomputable def saved : ExecutionComposition.Certificate Input.timing program.env physical
    (Lifetimes.initial (ResidentSurgery.inputs 702)) (Protocol.initial []) 1413 where
  memoryAfter := (ResidentSurgery.saved 702).memoryAfter
  protocolAfter := (ResidentSurgery.saved 702).protocolAfter
  lifetime := by rw [← saved_normalized, NormalizedExecution.memory_run]
                 exact (ResidentSurgery.saved 702).lifetime
  protocol := by rw [← saved_normalized, NormalizedExecution.protocol_run]
                 exact (ResidentSurgery.saved 702).protocol
  peakBound := (ResidentSurgery.saved 702).peakBound.trans (by decide)

theorem returns : ReadyPortExecution.Boundary (ResidentSurgery.outputs 702) 267840 1413
    saved.memoryAfter saved.protocolAfter := (ResidentSurgery.returns 702).weaken (by decide)

def relocated (values : String → Nat) := physical.map
  (RegisterOffset.operation program.env (CallerPrefixNormalization.quantum values)
    (CallerPrefixNormalization.records values))

theorem normalized (globals locals : Bindings) (epoch : Nat)
    (supplied : ParameterScope.Supplies CallerSource.scope (locals ++ globals)) :
    NormalizedExecution.operations program.env (preparationOps globals locals epoch) =
      (relocated (envOf (locals ++ globals))).map (ClockTranslation.operation program.env epoch) := by
  have prepare := CallerPreparation.normalized globals locals epoch
    (SourceLoopFamily.restrict supplied (by
      intro name member
      simp only [PreparationSource.scope, CallerSource.scope, List.mem_cons] at member ⊢
      tauto))
  have operate := CallerSurgery.normalized globals locals epoch supplied
  change NormalizedExecution.operations program.env
    (PreparationSource.operations globals locals epoch ++ SurgeryExpansion.operations globals locals epoch) = _
  rw [show ∀ a b, NormalizedExecution.operations program.env (a ++ b) =
      NormalizedExecution.operations program.env a ++ NormalizedExecution.operations program.env b
    from fun _ _ ↦ by simp only [NormalizedExecution.operations, List.map_append]]
  rw [prepare, operate, CallerPrefixNormalization.preparation, CallerPrefixNormalization.surgery]
  simp only [relocated, physical, List.map_append]

theorem apart (values : String → Nat) (foreign : List Key)
    (outside : ∀ key ∈ foreign, key.1 = .data ∧
      (key.2 < CallerSurgery.data values ∨ CallerSurgery.data values+729 ≤ key.2)) :
    LifetimeFraming.apart program.env (Lifetimes.initial foreign).live (relocated values) := by
  intro op member key touched
  apply CallerPrefixExecution.separate values foreign outside op ?_ key touched
  obtain ⟨original, used, rfl⟩ := List.mem_map.mp member
  apply List.mem_map.mpr
  refine ⟨original, ?_, rfl⟩
  change original ∈ _ ++ _ at used
  change original ∈ _ ++ (_ ++ _)
  rcases List.mem_append.mp used with prepare | surgery
  · exact List.mem_append_left _ prepare
  · exact List.mem_append_right _ (List.mem_append_left _ surgery)

/-- A memory proof uses no protocol hypothesis: the independent protocol certificate remains
responsible for actual records. The auxiliary empty protocol only extracts the saved lifetime. -/
theorem ready_memory {ports : List Key} {time bound : Nat} {before : CallMemory.State}
    (incoming : Boundary ports time bound before) (healthy : Coherent before) :
    ReadyPortExecution.Boundary ports time bound before.outside (Protocol.initial []) :=
  ⟨⟨rfl, incoming.closed.ready, incoming.closed.clock,
    by simpa only [List.length_map] using healthy.1,
    incoming.closed.localPeak, Nat.zero_le _⟩, incoming.ports⟩

theorem prefix_source (i : Nat) : Expands Input.program.gadgets Input.program.witness
    (ReadoutServices.locals i) [] (ReadoutServices.epoch i)
    (.seq PreparationSource.preparation SurgerySource.loop)
    (preparationOps Input.program.witness (ReadoutServices.locals i) (ReadoutServices.epoch i)) :=
  .seq (PreparationSource.source _ _ _ []
    (SourceLoopFamily.restrict (ReadoutLower.root_iteration_scope i) (by
      intro name member
      simp only [PreparationSource.scope, CallerSource.scope, List.mem_cons] at member ⊢
      tauto)))
    (CallerSource.surgery_source _ _ _ [] (ReadoutLower.root_iteration_scope i))

theorem closed_run {ops : List SysOp} {before after : Ledger}
    (closed : ops.all (opClosed []) = true)
    (ran : Lifetimes.run Input.timing program.env ops before = some after) :
    Lifetimes.run Input.timing Input.program.env ops before = some after := by
  have moved := IdentityTransport.memory_run OperandNormalization.identity Input.timing
    (ClosedOperationEnvironment.images program.env Input.program.env ops closed) before
  simpa only [OperandNormalization.memory, ran, Option.map_some] using moved

theorem prepare (i : Nat) (legal : i < 3) {before : CallMemory.State}
    (incoming : Boundary CallerPrefixInstances.resident (ReadoutServices.epoch i) 2871 before)
    (healthy : Coherent before) :
    ∃ after, CallMemory.run Input.timing Input.program.env
      (CallMemory.events Input.program.env ((preparationOps Input.program.witness (ReadoutServices.locals i)
        (ReadoutServices.epoch i)).map CallMemory.Action.primitive)) before = some after ∧
      Boundary (CallerPrefixInstances.outputs i) (ReadoutServices.epoch i+267840) 2871 after ∧
      Coherent after := by
  let values := CallerPrefixInstances.values i
  have count : (CallerPrefixInstances.foreign i).length+1413 = 2871 := by
    rw [CallerPrefixInstances.count i legal]
  have entry := (ready_memory incoming healthy).reorder (CallerPrefixInstances.input_order i legal)
  rw [← count] at entry
  have nonempty : relocated values ≠ [] := by simp [relocated, physical, PreparationSource.localOps]
  obtain ⟨result, returned, _, _⟩ := ReadyCallTransport.enter
    (CallerPrefixExecution.mapping values)
    (RegisterOffset.images program.env (CallerPrefixNormalization.quantum values)
      (CallerPrefixNormalization.records values) physical)
    saved returns nonempty (CallerPrefixInstances.foreign i) (ReadoutServices.epoch i)
    (normalized _ _ _ (ReadoutLower.root_iteration_scope i))
    (apart values _ (CallerPrefixInstances.outside i legal)) entry
    (by intro op member record present; simp [Protocol.initial] at present)
  have ports := (returned.reorder (CallerPrefixInstances.output_order i legal)).weaken count.le
  have ready := ports.ready
  rw [Nat.add_comm 267840 (ReadoutServices.epoch i)] at ready
  exact execute incoming healthy (closed_run
    (SourceEnvironmentLayout.expanded_closed (prefix_source i)) result.lifetime)
    ports.ports ready.ready ready.memoryClock ready.peak

theorem cleanup (i : Nat) (legal : i < 3) {before : CallMemory.State}
    (incoming : Boundary (CallerPrefixInstances.outputs i)
      (CallerMaintenanceGeometry.finish i) 2871 before) (healthy : Coherent before) :
    ∃ after, CallMemory.run Input.timing Input.program.env
      (CallMemory.events Input.program.env ((CallerFinalization.operations Input.program.witness
        (ReadoutServices.locals i) (ReadoutServices.epoch i)).map CallMemory.Action.primitive))
      before = some after ∧
      Boundary CallerPrefixInstances.resident (CallerFinalizationGeometry.endAt i) 2871 after ∧
      Coherent after := by
  obtain ⟨final, ran, ports, room, _, ready, clock⟩ :=
    CallerFinalizationLifetime.enter i legal (ready_memory incoming healthy)
  rw [← CallerFinalizationGeometry.normalized i legal, NormalizedExecution.memory_run] at ran
  have source := CallerFinalization.source Input.program.witness (ReadoutServices.locals i)
    (ReadoutServices.epoch i) [] (ReadoutLower.root_iteration_scope i)
  exact execute incoming healthy (closed_run (SourceEnvironmentLayout.expanded_closed source) ran)
    ports ready clock room

#verify_clean saved_normalized
#verify_clean saved
#verify_clean returns
#verify_clean normalized
#verify_clean apart
#verify_clean ready_memory
#verify_clean prefix_source
#verify_clean closed_run
#verify_clean prepare
#verify_clean cleanup
end FormalRV.Examples.GE2021Readout.CallerPrimitiveMemory
