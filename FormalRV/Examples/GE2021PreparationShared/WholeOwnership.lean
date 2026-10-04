import FormalRV.Examples.GE2021PreparationShared.PreparationOwnership
import FormalRV.Examples.GE2021PreparationShared.WholeWitness
import FormalRV.QParamSpecSys.SourceAssembly.MaterializeScopeExtension

/-! Canonical whole-call ownership admission for the parsed preparation, at its
actual witness. Interval rules hide private footprints at every extraction call. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeOwnership
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open PreparationOwnership (Box)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
set_option Elab.async false

noncomputable def allocation (globals : Bindings) : Box globals [] [] 0 EncoderInput.allocation 0 36800 := by
  rw [AllocationLoop.structure_eq]
  apply BoundedOwnership.loop 0 92 400 _ _ (fun i ↦ i*400) (fun i ↦ i*400+400) rfl rfl rfl
  · intro i _
    simp only [Nat.zero_add]
    exact BoundedOwnership.operation AllocationLoop.raw
  · intro i j earlier _; omega
  · intro i inside; constructor <;> omega

noncomputable def release (globals : Bindings) : Box globals [] [] 0 FinalRelease.program 11396320 11396320 := by
  have source := MaterializeScopeExtension.expands (FinalRelease.source [])
    (BindingExtension.empty globals) [] (BindingExtension.empty globals)
  have plain : PrimitiveSourceAssembly.noCalls FinalRelease.program = true := by
    rw [FinalRelease.structure_eq]; rfl
  have admitted : GadgetServices.check Input.timing EncoderInput.env
      (VerifiedResources.factoryDemand []) WholeServices.releaseParent [FinalRelease.op] = true := by
    have saved := WholeServices.release_admitted
    change ReservationAdmission.parentFits
      (PrimitiveServiceGroups.groups Input.timing EncoderInput.env
        (VerifiedResources.factoryDemand []) [FinalRelease.op]) WholeServices.releaseParent = true at saved
    rw [PrimitiveServiceGroups.parent_eq] at saved
    exact saved
  let saved : GadgetServices.CertifiedGroup Input.timing EncoderInput.env
      (VerifiedResources.factoryDemand []) := ⟨WholeServices.releaseParent, [FinalRelease.op], admitted⟩
  let moved := SourceEnvironmentGroups.group (toGlobals := globals) saved
    (SourceEnvironmentLayout.expanded_closed (FinalRelease.source []))
  exact BoundedOwnership.primitive source plain moved.accepted

noncomputable def tail (globals : Bindings) : Box globals [] [] 0 EncoderInput.tail 1735720 11396320 := by
  rw [FinalRelease.tail_structure]
  exact BoundedOwnership.widen
    (BoundedOwnership.sequence (PreparationOwnership.maintenance globals [] (by rfl))
      (release globals) (Nat.le_refl _)) _ _ (by decide) (by decide)

theorem encoder_windows (globals : Bindings) (op : SysOp) (member : op ∈ EncoderInput.operations) :
    36800 ≤ 0 + op.startAt.toNs (envOf ([] ++ globals)) ∧
    SourceCompletion.opEnd Input.timing globals [] 0 op ≤ 1735720 := by
  have facts := Bool.and_eq_true_iff.mp (List.all_eq_true.mp EncoderInput.normalized op member)
  have normal := of_decide_eq_true facts.2
  have image := ClosedOperationEnvironment.image EncoderInput.env (envOf globals) op facts.1
  constructor
  · simpa only [List.nil_append, Nat.zero_add, image.start] using (EncoderServices.windows op member).1
  · rw [← SourceCompletionExtension.op_end_equal (globals := []) (locals := []) (targetGlobals := globals) (targetLocals := [])
      (BindingExtension.empty globals) facts.1]
    change (instantiateOp [] 0 op).startAt.toNs EncoderInput.env +
      opHoldNsAt Input.timing EncoderInput.env (instantiateOp [] 0 op).kind ≤ _
    rw [normal]
    exact (EncoderServices.windows op member).2

noncomputable def body (globals : Bindings) : Box globals [] [] 0 Input.program.body 0 11396320 := by
  rw [EncoderInput.exact_source]
  let rest := PrimitiveOwnershipPrefix.block EncoderInput.operations (encoder_windows globals) (tail globals)
  exact BoundedOwnership.widen
    (BoundedOwnership.sequence (allocation globals) rest (by decide)) _ _ (by decide) (by decide)

noncomputable def certificate : SourceOwnership.Certificate Input.timing Input.program := (body Input.program.witness).ownership

theorem quantum_exclusion : certificate.regions.Pairwise (fun a b ↦
    SourceOwnership.interferes a b = true → List.Disjoint a.footprint b.footprint) :=
  certificate.pairwise_disjoint

#verify_clean allocation
#verify_clean release
#verify_clean tail
#verify_clean encoder_windows
#verify_clean body
#verify_clean certificate
#verify_clean quantum_exclusion
end FormalRV.Examples.GE2021PreparationShared.WholeOwnership
