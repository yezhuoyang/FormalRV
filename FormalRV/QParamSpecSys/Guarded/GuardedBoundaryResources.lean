import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryAssembly

/-! Join canonical boundary admission with an independently composed physical/protocol proof.
Exact source reification identifies the same operation list. Neither ownership admission nor
physical execution can stand in for the other, and no interpreter is rerun by this rule.
-/
namespace FormalRV.QParamSpecSys.GuardedBoundaryAssembly
open FormalRV.System.SysProg Materialize SystemInstrumentPaths SystemInstrumentTrace
open GadgetServices
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat}
  {extra : MachineContract.Axis → SysOp → Nat} {trace : List Event}
  {block : Block timing env extra trace} {inputs : List Lifetimes.Key}
  {supply : MachineContract.Supply} {bound finish : Nat}

theorem Admission.prefix_separation (admission : Admission block inputs supply bound finish)
    {front rest : List CallMemory.Event}
    (partition : CallMemory.events env block.actions = front ++ rest) :
    ∃ middle, CallMemory.run timing env front (CallMemory.initial inputs) = some middle ∧
      CallMemorySeparation.Separated middle ∧ CallMemory.demand middle ≤ bound := by
  obtain ⟨middle, ran, separated, peak⟩ :=
    CallMemorySeparation.prefix_separated admission.memory partition
  exact ⟨middle, ran, separated, peak.trans admission.peak⟩

theorem Admission.completion (admission : Admission block inputs supply bound finish) :
    TextResourceAudit.completionNs timing env block.ops ≤ finish := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  obtain ⟨op, inOps, rfl⟩ := List.mem_map.mp member
  obtain ⟨group, inGroups, inGroup⟩ := List.mem_flatMap.mp inOps
  have checked := group.accepted
  simp only [GadgetServices.check, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at checked
  have ends := (checked.1.2 _ (List.mem_map.mpr ⟨op, inGroup, rfl⟩)).2
  exact ends.trans (of_decide_eq_true (List.all_eq_true.mp admission.windows group inGroups))

/-- Supply the existing composed state proof and all primitive validity checks. Complete
opaque-window service admission constructs the canonical machine check for the same source. -/
def Admission.verified {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat}
    {block : Block timing env (VerifiedResources.factoryDemand factories) trace}
    (admission : Admission block (VerifiedResources.dataInputs dataWidth) supply bound finish)
    (state : LocalImplementation timing env (Lifetimes.initial (VerifiedResources.dataInputs dataWidth))
      (Protocol.initial []) bound trace)
    (supported : state.ops.all (VerifiedResources.supported env) = true)
    (factoriesFit : state.ops.all (VerifiedResources.factoryFits timing env factories) = true)
    (timed : state.ops.all (MachineContract.timed timing env) = true)
    (closed : VerifiedResources.closed state.execution.memoryAfter = true)
    (complete : Protocol.complete state.execution.protocolAfter = true) :
    VerifiedResources.Certificate timing env supply factories dataWidth (asProgram state.ops) := by
  apply ExecutionComposition.verified state.execution supported factoriesFit closed complete
  apply machine_check_of_reservations block.groups
  · rw [SystemPathReification.unique state.reifies block.exact]
    exact List.Perm.refl _
  · exact admission.services_at
  · exact admission.qubits
  · exact timed

/-- The program upper bound includes completion of all full call windows, even if some
instructions are skipped. The physical ledger remains the exact one constructed locally. -/
theorem Admission.written_upper {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat}
    {block : Block timing env (VerifiedResources.factoryDemand factories) trace}
    (admission : Admission block (VerifiedResources.dataInputs dataWidth) supply bound finish)
    (state : LocalImplementation timing env (Lifetimes.initial (VerifiedResources.dataInputs dataWidth))
      (Protocol.initial []) bound trace)
    (supported : state.ops.all (VerifiedResources.supported env) = true)
    (factoriesFit : state.ops.all (VerifiedResources.factoryFits timing env factories) = true)
    (timed : state.ops.all (MachineContract.timed timing env) = true)
    (closed : VerifiedResources.closed state.execution.memoryAfter = true)
    (complete : Protocol.complete state.execution.protocolAfter = true) :
    AuthoredResourceSpec.Budget.check ⟨bound, finish⟩
      (admission.verified state supported factoriesFit timed closed complete) = true := by
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨state.execution.peakBound, ?_⟩
  apply List.all_eq_true.mpr
  intro window member
  have ended : TextResourceAudit.completionNs timing env state.ops ≤ finish := by
    rw [SystemPathReification.unique state.reifies block.exact]
    exact admission.completion
  exact decide_eq_true ((TextResourceAudit.completion_le_iff _ _ _ _).mp ended window member)

theorem Admission.certified_block {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat}
    {block : Block timing env (VerifiedResources.factoryDemand factories) trace}
    (admission : Admission block (VerifiedResources.dataInputs dataWidth) supply bound finish)
    (state : LocalImplementation timing env (Lifetimes.initial (VerifiedResources.dataInputs dataWidth))
      (Protocol.initial []) bound trace)
    (supported : state.ops.all (VerifiedResources.supported env) = true)
    (factoriesFit : state.ops.all (VerifiedResources.factoryFits timing env factories) = true)
    (timed : state.ops.all (MachineContract.timed timing env) = true)
    (closed : VerifiedResources.closed state.execution.memoryAfter = true)
    (complete : Protocol.complete state.execution.protocolAfter = true) :
    ∃ checked : VerifiedResources.Certificate timing env supply factories dataWidth
        (asProgram block.ops), checked.ops = block.ops ∧
      AuthoredResourceSpec.Budget.check ⟨bound, finish⟩ checked = true := by
  rw [← SystemPathReification.unique state.reifies block.exact]
  exact ⟨admission.verified state supported factoriesFit timed closed complete, rfl,
    admission.written_upper state supported factoriesFit timed closed complete⟩

#verify_clean Admission.prefix_separation
#verify_clean Admission.completion
#verify_clean Admission.verified
#verify_clean Admission.written_upper
#verify_clean Admission.certified_block
end FormalRV.QParamSpecSys.GuardedBoundaryAssembly
