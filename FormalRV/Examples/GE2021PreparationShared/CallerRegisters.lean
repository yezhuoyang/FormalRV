import FormalRV.Examples.GE2021PreparationShared.CallerTrace
import FormalRV.QParamSpecSys.Normalization.RegisterBoundsTransport

/-! The source's virtual register widths cover every relocated operand. These widths
count SSA identities, independently of the much smaller simultaneous physical peak. -/
namespace FormalRV.Examples.GE2021PreparationShared.CallerRegisters
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false

def totals : Totals := ⟨.lit 0, .lit 50385, .lit 19656, .lit 59656⟩

theorem saved : RetainedPreparation.ops.all
    (VerifiedResources.withinDeclarations env CallerStatic.totals) = true := by
  apply List.all_eq_true.mpr
  intro op member
  have present : op ∈ WholeSource.operations :=
    RetainedPreparation.partition ▸ List.mem_append_left _ member
  have checked := List.all_eq_true.mp WholeStatic.checked op present
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2

theorem quantum (abase sbase : Nat) (limit : abase ≤ 30000) :
    ∀ key, RegisterBoundsTransport.quantum env CallerStatic.totals key = true →
      RegisterBoundsTransport.quantum env totals
        ((RetainedRelocation.rho abase sbase).qubit key) = true := by
  rintro ⟨reg, index⟩ good
  cases reg <;>
    simp_all [RegisterBoundsTransport.quantum, CallerStatic.totals, totals, nexpr_eval,
      RetainedRelocation.rho, RegisterOffset.frameRenaming,
      IdentityTransport.Renaming.ofIndices, RetainedRelocation.quantum] <;> omega

theorem classical (abase sbase : Nat) (limit : sbase ≤ 40000) :
    ∀ key, RegisterBoundsTransport.classical env CallerStatic.totals key = true →
      RegisterBoundsTransport.classical env totals
        ((RetainedRelocation.rho abase sbase).classical key) = true := by
  rintro ⟨reg, index⟩ good
  cases reg <;>
    simp_all [RegisterBoundsTransport.classical, CallerStatic.totals, totals, nexpr_eval,
      RetainedRelocation.rho, RegisterOffset.frameRenaming,
      IdentityTransport.Renaming.ofIndices, RetainedRelocation.classical] <;> omega

theorem call (abase sbase epoch : Nat) (qubits : abase ≤ 30000) (records : sbase ≤ 40000) :
    (RelocatedOperations.atEpoch abase sbase epoch).all
      (VerifiedResources.withinDeclarations env totals) = true := by
  have normalized : ((RelocatedOperations.atEpoch abase sbase epoch).map
      (OperandNormalization.operation env)).all
        (VerifiedResources.withinDeclarations env totals) = true := by
    rw [RelocatedOperations.normalized_epoch]
    simp only [RetainedRelocation.operations, List.all_map, Function.comp_def]
    apply List.all_eq_true.mpr
    intro op member
    apply RegisterBoundsTransport.image
      (RegisterOffset.image env (RetainedRelocation.quantum abase)
        (RetainedRelocation.classical sbase) (ClockTranslation.operation env epoch op))
      CallerStatic.totals totals (quantum abase sbase qubits) (classical abase sbase records)
    rw [RegisterBoundsTransport.clock]
    exact List.all_eq_true.mp saved op member
  apply List.all_eq_true.mpr
  intro op member
  exact RegisterBoundsTransport.normalized env totals op
    (List.all_eq_true.mp normalized _ (List.mem_map.mpr ⟨op, member, rfl⟩))

theorem bound : CallerTrace.operations.all (VerifiedResources.withinDeclarations env totals) =
    true := by
  simp only [CallerTrace.operations, List.all_append,
    call 17 13 7 (by decide) (by decide),
    call 30000 40000 11396367 (by decide) (by decide)]
  decide +kernel

theorem actual : CallerTrace.operations.all
    (VerifiedResources.withinDeclarations RelocationInput.program.env totals) = true := by
  apply List.all_eq_true.mpr
  intro op member
  exact RegisterBoundsTransport.image
    (ClosedOperationEnvironment.image env RelocationInput.program.env op
      (List.all_eq_true.mp CallerTrace.closed op member)) totals totals
    (fun _ good ↦ good) (fun _ good ↦ good) (List.all_eq_true.mp bound op member)

#verify_clean saved
#verify_clean quantum
#verify_clean classical
#verify_clean call
#verify_clean bound
#verify_clean actual
end FormalRV.Examples.GE2021PreparationShared.CallerRegisters
