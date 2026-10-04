import FormalRV.Examples.GE2021PreparationShared.WholeStatic
import FormalRV.Examples.GE2021PreparationShared.WholePhysical
import FormalRV.Examples.GE2021PreparationShared.WholeSourceCertificate
import FormalRV.Examples.GE2021PreparationShared.WholeAllocations
import FormalRV.Examples.GE2021PreparationShared.WholeLowerBounds
import FormalRV.QParamSpecSys.Materialize.MaterializeCompleteness
import FormalRV.QParamSpecSys.SourceAssembly.SourceCompletionTransport
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Complete canonical VM admission for the standalone encoded-Y+ preparation
fragment, bound to its parsed machine, program and public gadget specifications.
This fragment is not cPrepMasked or the complete GE2021 Shor program. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeCertificate
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem supported : WholeSource.operations.all (VerifiedResources.supported Input.program.env) = true :=
  List.all_eq_true.mpr (fun op member ↦
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp WholeStatic.actual op member)).1).1).1)

theorem factories : WholeSource.operations.all
    (VerifiedResources.factoryFits Input.timing Input.program.env []) = true :=
  List.all_eq_true.mpr (fun op member ↦
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp WholeStatic.actual op member)).1).1).2)

theorem bounds : WholeSource.operations.all
    (VerifiedResources.withinDeclarations Input.program.env WholeStatic.totals) = true :=
  List.all_eq_true.mpr (fun op member ↦
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp WholeStatic.actual op member)).1).2)

theorem timed : WholeSource.operations.all (MachineContract.timed Input.timing Input.program.env) = true :=
  List.all_eq_true.mpr (fun op member ↦
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp WholeStatic.actual op member)).2)

def totals : Totals := ⟨.lit 0, .lit 20385, .lit 19656, .lit 19656⟩

/-- The implementation uses no classical-control addresses; the parsed header
nevertheless declares their full virtual register, which must match exactly. -/
theorem declared_bounds : WholeSource.operations.all
    (VerifiedResources.withinDeclarations Input.program.env totals) = true := by
  apply List.all_eq_true.mpr
  intro op member
  apply RegisterBoundsTransport.image
    (ClosedOperationEnvironment.image Input.program.env Input.program.env op
      (List.all_eq_true.mp WholeWitness.closed op member)) WholeStatic.totals totals
  · intro key good
    exact good
  · rintro ⟨reg, index⟩ good
    cases reg with
    | c =>
      change decide (index < 0) = true at good
      have impossible := of_decide_eq_true good
      omega
    | syndrome => exact good
  · exact List.all_eq_true.mp bounds op member

noncomputable def composed : ExecutionComposition.Certificate Input.timing Input.program.env
    WholeSource.operations (Lifetimes.initial (VerifiedResources.dataInputs 0))
    (Protocol.initial []) 1358 where
  memoryAfter := WholePhysical.ledger
  protocolAfter := WholeWitness.protocol.choose
  lifetime := WholePhysical.lifetime
  protocol := WholeWitness.protocol.choose_spec.1
  peakBound := WholePhysical.peak

/-- Keep checker assembly abstract; never simplify the 166,868-operation
interpreter in this caller merely to package its already saved execution. -/
noncomputable def region : VerifiedResources.Certificate Input.timing Input.program.env
    Input.supply [] 0 (Materialize.asProgram WholeSource.operations) :=
  ExecutionComposition.verified composed supported factories
    (by change VerifiedResources.closed WholePhysical.ledger = true
        simp only [VerifiedResources.closed, WholePhysical.returned, List.all_nil])
    WholeWitness.protocol.choose_spec.2
    (WholeAdmission.services.machine_check (List.Perm.of_eq WholeWitness.exact_ops.symm) 1358
      (by decide +kernel : 1358 ≤ Input.supply.qubits) timed)

theorem executable : ∃ fuel, Materialize.materialize fuel Input.program.witness
    Input.program.gadgets Input.program.body = some WholeSource.operations :=
  MaterializeCompleteness.executable WholeAdmission.source WholeAdmission.services.declarations

noncomputable def file : StructuredResources.FileCertificate Input.timing Input.supply [] Input.program where
  totals := totals
  declared := by rfl
  parameterPoint := by rfl
  widthsClosed := by rfl
  timingDeclared := by decide +kernel
  fuel := executable.choose
  ops := WholeSource.operations
  materialized := executable.choose_spec
  region := region
  bounds := declared_bounds

noncomputable def physical : ProgramResourceBounds.Certificate Input.machineFields
    (PlacementContract.fields []) Input.program where
  timing := Input.timing
  supply := Input.supply
  factories := []
  budget := WholeAdmission.budget
  machine := Input.machine_bound
  factorySpecs := by intro item member; cases member
  budgetSpec := WholeAdmission.named
  execution := file
  accepted := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (WholePhysical.peak.trans (by decide : 1358 ≤ WholeAdmission.budget.qubits)), ?_⟩
    apply List.all_eq_true.mpr
    intro window member
    exact decide_eq_true (((TextResourceAudit.completion_le_iff _ _ _ _).mp WholeWitness.upper
      window member).trans (by decide : 11396320 ≤ WholeAdmission.budget.runtimeNs))

noncomputable def certificate : VMResources.Certificate Input.machineFields
    (PlacementContract.fields []) Input.program where
  physical := physical
  source := {
    ownership := WholeSourceCertificate.obligations.ownership
    services := WholeSourceCertificate.obligations.services
    completion := ⟨WholeWitness.completed.fuel,
      SourceCompletionTransport.deadline_mono WholeWitness.completed.accepted
        (by decide : 11396320 ≤ WholeAdmission.budget.runtimeNs)⟩ }

theorem upper : max certificate.physical.execution.region.ledger.peak
      certificate.source.services.memory.final.peak ≤ 1358 ∧
    TextResourceAudit.completionNs Input.timing Input.program.env
      certificate.physical.execution.ops ≤ 11396320 :=
  ⟨max_le WholePhysical.peak WholeMemory.peak, WholeWitness.upper⟩

theorem written_lower : DeclaredLowerBounds.readLower (PlacementContract.fields []) =
    some (⟨729, 9568125⟩ : AuthoredResourceSpec.Budget) := by rfl

/-- The lower bound ranges over independently admitted permutations and retimings,
not just the compiler's chosen issue times. -/
theorem every_schedule {width : Nat} {body : SysProg}
    (candidate : VerifiedResources.Certificate Input.timing Input.program.env Input.supply [] width body)
    (same : ProgramResourceBounds.SameInstructions WholeSource.operations candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      9743500 ≤ TextResourceAudit.completionNs Input.timing Input.program.env candidate.ops :=
  WholeLowerBounds.both candidate same

/-- Exhibit an admitted member of the lower-bound class: it is nonempty, and
the lower and upper bounds concern the very same compiled source operations. -/
theorem realized_lower : 729 ≤ region.ledger.peak ∧
    9743500 ≤ TextResourceAudit.completionNs Input.timing Input.program.env region.ops :=
  every_schedule region (List.Perm.refl _)

/-- The written claim (`written_lower`) holds for every admitted schedule of this listing. It is
weaker than `every_schedule`: the claim counts 729 routed encoder sites, which any encoder of the
block needs, while this listing's encoder routes 2 sites for each of its 1,066 two-qubit gates. -/
theorem written_holds {width : Nat} {body : SysProg}
    (candidate : VerifiedResources.Certificate Input.timing Input.program.env Input.supply [] width body)
    (same : ProgramResourceBounds.SameInstructions WholeSource.operations candidate.ops) :
    729 ≤ candidate.ledger.peak ∧
      9568125 ≤ TextResourceAudit.completionNs Input.timing Input.program.env candidate.ops := by
  have h := every_schedule candidate same
  exact ⟨h.1, by omega⟩

theorem ssa : WholeTraceSSA.check Input.program.env certificate.physical.execution.ops = true :=
  WholeAllocations.checked

theorem all_machine_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight Input.timing Input.program.env axis
      (extra := VerifiedResources.factoryDemand []))
      (MachineContract.traceWindows Input.timing Input.program.env certificate.physical.execution.ops) time ≤
        MachineContract.capacity Input.supply axis :=
  ProgramResourceBounds.all_machine_services physical axis time

theorem all_call_reservations (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load certificate.source.services.block.groups axis time ≤
      MachineContract.capacity Input.supply axis := certificate.source.reserved_services axis time

#verify_clean supported
#verify_clean factories
#verify_clean bounds
#verify_clean timed
#verify_clean declared_bounds
#verify_clean composed
#verify_clean region
#verify_clean executable
#verify_clean file
#verify_clean physical
#verify_clean certificate
#verify_clean upper
#verify_clean written_lower
#verify_clean every_schedule
#verify_clean realized_lower
#verify_clean written_holds
#verify_clean ssa
#verify_clean all_machine_services
#verify_clean all_call_reservations
end FormalRV.Examples.GE2021PreparationShared.WholeCertificate
