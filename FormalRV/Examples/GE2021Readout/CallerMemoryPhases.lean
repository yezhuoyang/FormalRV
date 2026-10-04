import FormalRV.Examples.GE2021Readout.CallerPrimitiveMemory
import FormalRV.Examples.GE2021Readout.ActiveExtractionMemory
import FormalRV.Examples.GE2021Readout.MaintenanceMemoryLoop
import FormalRV.QParamSpecSys.SourceAssembly.SourcePrimitiveProjection

/-! Source-linked memory rules for all phases at every real small-readout caller position.
The actual heap is passed across each interface. Extraction bodies stay behind their proved
contracts; classical protocol and service admission are separate obligations. -/
namespace FormalRV.Examples.GE2021Readout.CallerMemoryPhases
open FormalRV.System.SysProg QParamSpecSys Materialize
open CallMemoryPortTransport PrimitiveCallMemoryPorts
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def project (locals : Bindings) (epoch : Nat) (source : SysProg) :=
  SourceActionProjection.actions Input.program.witness (ReadoutMemoryPlan.calls Input.program.witness)
    locals epoch source

def preparation (i : Nat) := project (ReadoutServices.locals i) (ReadoutServices.epoch i)
  (.seq PreparationSource.preparation SurgerySource.loop)
def active (i : Nat) := project (ReadoutServices.locals i) (ReadoutServices.epoch i)
  ActiveExtractionSource.loop
def maintenance (i patch slot : Nat) := project (CallerMaintenanceGeometry.locals i patch)
  (ReadoutServices.epoch i+slot*9660600) MaintenanceSource.loop
def finalization (i : Nat) := project (ReadoutServices.locals i) (ReadoutServices.epoch i)
  FinalizationSource.body

theorem preparation_exact (i : Nat) : preparation i =
    (CallerPrimitiveMemory.preparationOps Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i)).map CallMemory.Action.primitive :=
  SourcePrimitiveProjection.exact (ReadoutSourceLayout.family Input.program.witness)
    (ReadoutMemoryPlan.calls Input.program.witness) (ReadoutMemoryPlan.local_exact Input.program.witness)
    (by rfl) (by rfl) (CallerPrimitiveMemory.prefix_source i)

theorem finalization_exact (i : Nat) : finalization i =
    (CallerFinalization.operations Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i)).map CallMemory.Action.primitive :=
  SourcePrimitiveProjection.exact (ReadoutSourceLayout.family Input.program.witness)
    (ReadoutMemoryPlan.calls Input.program.witness) (ReadoutMemoryPlan.local_exact Input.program.witness)
    (by rfl) (by rfl) (CallerFinalization.source _ _ _ [] (ReadoutLower.root_iteration_scope i))

theorem ports (i : Nat) (legal : i < 3) : CallerPrefixInstances.outputs i =
    ExtractionLoopMemory.inputs 2187 (78679*i) 55 := by
  rw [CallerFinalizationLifetime.caller_ports i legal]
  simp only [CallerFinalizationLifetime.inputs, ExtractionLoopMemory.inputs,
    CallerPrefixInstances.resident, Nat.add_comm]

theorem prepare (i : Nat) (legal : i < 3) {before : CallMemory.State}
    (incoming : Boundary CallerPrefixInstances.resident (ReadoutServices.epoch i) 2871 before)
    (healthy : Coherent before) :
    ∃ after, CallMemory.run Input.timing Input.program.env
      (CallMemory.events Input.program.env (preparation i)) before = some after ∧
      Boundary (CallerPrefixInstances.outputs i) (ReadoutServices.epoch i+267840) 2871 after ∧
      Coherent after := by
  rw [preparation_exact]
  exact CallerPrimitiveMemory.prepare i legal incoming healthy

theorem active_run (i : Nat) (legal : i < 3) {before : CallMemory.State}
    (incoming : Boundary (CallerPrefixInstances.outputs i) (ReadoutServices.epoch i+267840) 2871 before)
    (healthy : Coherent before) :
    ∃ after, CallMemory.run Input.timing Input.program.env
      (CallMemory.events Input.program.env (active i)) before = some after ∧
      Boundary (CallerPrefixInstances.outputs i) (ReadoutServices.epoch i+9820440) 2871 after ∧
      Coherent after := by
  have patch : ActiveExtractionSource.data (CallerPrefixInstances.values i)+729 ≤ 2187 := by
    have coordinates := (CallerPrefixInstances.coordinates i legal).1
    change CallerSurgery.data (CallerPrefixInstances.values i)+729 ≤ 2187
    rw [coordinates]
    simp only [CallerPrefixInstances.left]
    omega
  have separate : 78679*i+55 ≤ ActiveExtractionSource.ancilla (CallerPrefixInstances.values i) := by
    change 78679*i+55 ≤ CallerPreparation.ancilla (CallerPrefixInstances.values i)+55
    rw [(CallerPrefixInstances.coordinates i legal).2.1]
  have localRule := fun state ready ↦ ActiveExtractionMemory.run_actions Input.program.witness
    (ReadoutServices.locals i) (ReadoutServices.epoch i) 2187 (78679*i) 55 2871 state ready
    patch separate (by decide)
  have caller := incoming
  rw [ports i legal] at caller
  obtain ⟨after, ran, ready⟩ := CallMemoryPortTransport.triple localRule before caller
  have same := ActiveExtractionMemory.projected Input.program.witness
    (ReadoutServices.locals i) (ReadoutServices.epoch i)
  change project (ReadoutServices.locals i) (ReadoutServices.epoch i)
    ActiveExtractionSource.loop = _ at same
  rw [← ports i legal] at ready
  refine ⟨after, ?_, ready, run_coherent healthy ran⟩
  change CallMemory.run _ _ (CallMemory.events _ (project _ _ _)) _ = _
  rw [same]
  exact ran

theorem maintenance_run (i patch slot : Nat) (legal : i < 3) (inside : patch < 3)
    {before : CallMemory.State}
    (incoming : Boundary (CallerPrefixInstances.outputs i)
      (CallerMaintenanceGeometry.start i slot) 2871 before) (healthy : Coherent before) :
    ∃ after, CallMemory.run Input.timing Input.program.env
      (CallMemory.events Input.program.env (maintenance i patch slot)) before = some after ∧
      Boundary (CallerPrefixInstances.outputs i)
        (CallerMaintenanceGeometry.start i slot+9660600) 2871 after ∧ Coherent after := by
  have covered : MaintenanceNormalization.data
      (envOf (CallerMaintenanceGeometry.locals i patch ++ Input.program.witness))+729 ≤ 2187 := by
    rw [(CallerMaintenanceGeometry.coordinates i patch).1]
    omega
  have separate : 78679*i+55 ≤ MaintenanceNormalization.ancilla
      (envOf (CallerMaintenanceGeometry.locals i patch ++ Input.program.witness)) := by
    rw [(CallerMaintenanceGeometry.coordinates i patch).2.1]
    simp only [CallerMaintenanceGeometry.ancilla]
    omega
  have localRule := fun state ready ↦ MaintenanceMemoryLoop.from_caller Input.program.witness
    (CallerMaintenanceGeometry.locals i patch) (ReadoutServices.epoch i+slot*9660600)
    2187 (78679*i) 55 2871 state ready covered separate (by decide)
  have caller := incoming
  rw [ports i legal] at caller
  obtain ⟨after, ran, ready⟩ := CallMemoryPortTransport.triple localRule before caller
  have same := MaintenanceMemoryLoop.projected Input.program.witness
    (CallerMaintenanceGeometry.locals i patch) (ReadoutServices.epoch i+slot*9660600)
  have deadline : ReadoutServices.epoch i+slot*9660600+19481040 =
      CallerMaintenanceGeometry.start i slot+9660600 :=
    ((Nat.add_assoc (ReadoutServices.epoch i+slot*9660600) 9820440 9660600).trans
      (congrArg (ReadoutServices.epoch i+slot*9660600+·)
        (show 9820440+9660600 = 19481040 by decide))).symm
  rw [← ports i legal, deadline] at ready
  refine ⟨after, ?_, ready, run_coherent healthy ran⟩
  change CallMemory.run _ _ (CallMemory.events _ (SourceActionProjection.actions _ _ _ _ _)) _ = _
  rw [same]
  exact ran

theorem cleanup (i : Nat) (legal : i < 3) {before : CallMemory.State}
    (incoming : Boundary (CallerPrefixInstances.outputs i)
      (CallerMaintenanceGeometry.finish i) 2871 before) (healthy : Coherent before) :
    ∃ after, CallMemory.run Input.timing Input.program.env
      (CallMemory.events Input.program.env (finalization i)) before = some after ∧
      Boundary CallerPrefixInstances.resident (CallerFinalizationGeometry.endAt i) 2871 after ∧
      Coherent after := by
  rw [finalization_exact]
  exact CallerPrimitiveMemory.cleanup i legal incoming healthy

#verify_clean preparation_exact
#verify_clean finalization_exact
#verify_clean ports
#verify_clean prepare
#verify_clean active_run
#verify_clean maintenance_run
#verify_clean cleanup
end FormalRV.Examples.GE2021Readout.CallerMemoryPhases
