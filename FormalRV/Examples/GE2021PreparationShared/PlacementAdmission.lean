import FormalRV.Examples.GE2021PreparationShared.StaticSeed
import FormalRV.Examples.GE2021PreparationShared.PlacementContract
import FormalRV.QParamSpecSys.Relocation.BorrowedAncillaAdmission
import FormalRV.QParamSpecSys.Normalization.RegisterBoundsTransport
import FormalRV.QParamSpecSys.Closed.ClosedEnvironmentResources

/-! Canonical static admission for every relocated extraction, with arbitrary caller
bindings. Register limits are separate from the simultaneous physical memory bound. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementAdmission
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round
open PlacementTemplate (ops reference relocated)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

def widths (ancilla syndrome : Nat) : Totals := ⟨.lit 0, .lit ancilla, .lit 0, .lit syndrome⟩

theorem supported (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    (ops globals data ancilla syndrome epoch).all
      (VerifiedResources.supported (envOf globals)) = true := by
  have normalized : (reference data ancilla syndrome epoch).all
      (VerifiedResources.supported Resource.program.env) = true := by
    simp only [reference, relocated, List.all_map, Function.comp_def]
    apply List.all_eq_true.mpr
    intro op member
    exact BorrowedAncillaAdmission.supported _ data ancilla syndrome op
      (List.all_eq_true.mp StaticSeed.supported op member)
  rw [← PlacementTemplate.normalized globals, OperandNormalizationAdmission.supported] at normalized
  apply List.all_eq_true.mpr
  intro op member
  rw [ClosedEnvironmentResources.supported Resource.program.env (envOf globals) op
    (List.all_eq_true.mp (PlacementContract.closed globals data ancilla syndrome epoch) op member)]
  exact List.all_eq_true.mp normalized op member

theorem factories (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data+729 ≤ ancilla) :
    (ops globals data ancilla syndrome epoch).all
      (VerifiedResources.factoryFits Input.timing (envOf globals) []) = true := by
  have normalized : (reference data ancilla syndrome epoch).all
      (VerifiedResources.factoryFits Input.timing Resource.program.env []) = true := by
    simp only [reference, relocated, List.all_map, Function.comp_def]
    apply List.all_eq_true.mpr
    intro op member
    change VerifiedResources.factoryFits Input.timing Resource.program.env []
      (BorrowedAncillaOperations.operation Resource.program.env data ancilla syndrome op) = true
    rw [ResourceTransport.factory_contract _ Input.timing []
      (BorrowedAncillaOperations.image _ 729 data ancilla syndrome separate op
        (List.all_eq_true.mp PlacementBounds.bounded op member))]
    exact List.all_eq_true.mp StaticSeed.factories op member
  rw [← PlacementTemplate.normalized globals, OperandNormalizationAdmission.factories] at normalized
  apply List.all_eq_true.mpr
  intro op member
  rw [IdentityTransport.factory_contract _ Input.timing []
    (ClosedOperationEnvironment.image Resource.program.env (envOf globals) op
      (List.all_eq_true.mp (PlacementContract.closed globals data ancilla syndrome epoch) op member))]
  exact List.all_eq_true.mp normalized op member

theorem timed (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    (ops globals data ancilla syndrome epoch).all
      (MachineContract.timed Input.timing (envOf globals)) = true := by
  have normalized : (reference data ancilla syndrome epoch).all
      (MachineContract.timed Input.timing Resource.program.env) = true := by
    simp only [reference, relocated, List.all_map, Function.comp_def]
    apply List.all_eq_true.mpr
    intro op member
    change MachineContract.timed Input.timing Resource.program.env
      (BorrowedAncillaOperations.operation Resource.program.env data ancilla syndrome op) = true
    rw [BorrowedAncillaAdmission.timed]
    exact List.all_eq_true.mp StaticSeed.timed op member
  rw [← PlacementTemplate.normalized globals] at normalized
  simp only [List.all_map, Function.comp_def, OperandNormalizationAdmission.timed] at normalized
  apply List.all_eq_true.mpr
  intro op member
  rw [ClosedEnvironmentResources.timed Resource.program.env (envOf globals) Input.timing op
    (List.all_eq_true.mp (PlacementContract.closed globals data ancilla syndrome epoch) op member)]
  exact List.all_eq_true.mp normalized op member

theorem bounds (globals : Bindings) (data ancilla syndrome epoch qlimit climit : Nat)
    (separate : data+729 ≤ ancilla) (qFits : ancilla+728 ≤ qlimit) (cFits : syndrome+728 ≤ climit) :
    (ops globals data ancilla syndrome epoch).all
      (VerifiedResources.withinDeclarations (envOf globals) (widths qlimit climit)) = true := by
  have normalized : (reference data ancilla syndrome epoch).all
      (VerifiedResources.withinDeclarations Resource.program.env (widths qlimit climit)) = true := by
    simp only [reference, relocated, List.all_map, Function.comp_def, RegisterBoundsTransport.clock]
    apply List.all_eq_true.mpr
    intro op member
    apply RegisterBoundsTransport.resourceImage
      (BorrowedAncillaOperations.image _ 729 data ancilla syndrome separate op
        (List.all_eq_true.mp PlacementBounds.bounded op member)) StaticSeed.widths (widths qlimit climit)
    · rintro ⟨reg, i⟩ good
      cases reg <;>
        simp only [RegisterBoundsTransport.quantum, StaticSeed.widths, widths, nexpr_eval,
          decide_eq_true_eq] at good ⊢
      all_goals simp_all [BorrowedAncillaOperations.placement, BorrowedAncillaPlacement.key]
      all_goals omega
    · rintro ⟨reg, i⟩ good
      cases reg <;>
        simp only [RegisterBoundsTransport.classical, StaticSeed.widths, widths, nexpr_eval,
          BorrowedAncillaOperations.placement, decide_eq_true_eq] at good ⊢ <;> omega
    · exact List.all_eq_true.mp StaticSeed.bounds op member
  rw [← PlacementTemplate.normalized globals] at normalized
  apply List.all_eq_true.mpr
  intro op member
  have saved := RegisterBoundsTransport.normalized Resource.program.env (widths qlimit climit) op
    (List.all_eq_true.mp normalized _ (List.mem_map.mpr ⟨op, member, rfl⟩))
  exact RegisterBoundsTransport.image
    (ClosedOperationEnvironment.image Resource.program.env (envOf globals) op
      (List.all_eq_true.mp (PlacementContract.closed globals data ancilla syndrome epoch) op member))
    (widths qlimit climit) (widths qlimit climit)
    (fun _ good ↦ good) (fun _ good ↦ good) saved

#verify_clean supported
#verify_clean factories
#verify_clean timed
#verify_clean bounds
end FormalRV.Examples.GE2021PreparationShared.PlacementAdmission
