import FormalRV.Examples.GE2021Round.LeafInput
import FormalRV.QParamSpecSys.Relocation.BorrowedAncillaOperations
import FormalRV.QParamSpecSys.Certificate.OperationListChecks

/-! Check the seed footprint once. All parameterized calls reuse this bound rather than
enumerating their 6,084 physical instructions or replaying the stored extraction execution. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementBounds
open FormalRV.System.SysProg QParamSpecSys GE2021Round
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem bounded : LeafInput.leafOps.all
    (BorrowedAncillaOperations.bounded Resource.program.env 729) = true := by
  have all : Resource.raw.all (BorrowedAncillaOperations.bounded Resource.program.env 729) = true := by
    sys_check_operations
  apply List.all_eq_true.mpr
  intro op member
  exact List.all_eq_true.mp all op (List.mem_of_mem_take member)

theorem images (data ancilla syndrome : Nat) (separate : data + 729 ≤ ancilla) :
    List.Forall₂ (ResourceTransport.OpImage
      (BorrowedAncillaOperations.placement 729 data ancilla syndrome separate)
      Resource.program.env Resource.program.env) LeafInput.leafOps
      (LeafInput.leafOps.map
        (BorrowedAncillaOperations.operation Resource.program.env data ancilla syndrome)) :=
  BorrowedAncillaOperations.images Resource.program.env 729 data ancilla syndrome separate
    LeafInput.leafOps bounded

#verify_clean bounded
#verify_clean images
end FormalRV.Examples.GE2021PreparationShared.PlacementBounds
