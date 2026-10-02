import FormalRV.Examples.GE2021PreparationShared.PlacementBounds
import FormalRV.Examples.GE2021PreparationShared.Input

/-! Once-only static checks of the saved extraction seed. The caller will transport
these four canonical checks, not run them again for each nested invocation. -/
namespace FormalRV.Examples.GE2021PreparationShared.StaticSeed
open FormalRV.System.SysProg QParamSpecSys GE2021Round
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def widths : Totals := ⟨.lit 729, .lit 728, .lit 0, .lit 728⟩

theorem checked : LeafInput.leafOps.all (fun op ↦
    VerifiedResources.supported Resource.program.env op &&
    VerifiedResources.factoryFits Input.timing Resource.program.env [] op &&
    VerifiedResources.withinDeclarations Resource.program.env widths op &&
    MachineContract.timed Input.timing Resource.program.env op) = true := by
  sys_check_operations

theorem supported : LeafInput.leafOps.all (VerifiedResources.supported Resource.program.env) = true :=
  List.all_eq_true.mpr (fun op member ↦
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked op member)).1).1).1)

theorem factories : LeafInput.leafOps.all
    (VerifiedResources.factoryFits Input.timing Resource.program.env []) = true :=
  List.all_eq_true.mpr (fun op member ↦
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked op member)).1).1).2)

theorem bounds : LeafInput.leafOps.all
    (VerifiedResources.withinDeclarations Resource.program.env widths) = true :=
  List.all_eq_true.mpr (fun op member ↦
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp checked op member)).1).2)

theorem timed : LeafInput.leafOps.all (MachineContract.timed Input.timing Resource.program.env) = true :=
  List.all_eq_true.mpr (fun op member ↦
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked op member)).2)

#verify_clean checked
#verify_clean supported
#verify_clean factories
#verify_clean bounds
#verify_clean timed
end FormalRV.Examples.GE2021PreparationShared.StaticSeed
