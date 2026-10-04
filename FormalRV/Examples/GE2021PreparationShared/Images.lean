import FormalRV.Examples.GE2021PreparationShared.Input
import FormalRV.Examples.GE2021Round.Trace
import FormalRV.QParamSpecSys.Relocation.BorrowedAncillaPlacement
import FormalRV.QParamSpecSys.Certificate.OperationImageChecks

/-! Check the compiler's two extraction implementations once, independently of either
lifetime derivation. These are local instruction equations, not execution assumptions. -/
namespace FormalRV.Examples.GE2021PreparationShared.Images
open FormalRV.System.SysProg QParamSpecSys GE2021Round
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option sys.operationImages.progressFile "compiler/_scratch/resource-review/ge2021-images.txt"

def env : String → Nat | "abase" => 729 | _ => 0
def placement := BorrowedAncillaPlacement.placement 729 0 729 (by decide +kernel)

theorem images : List.Forall₂ (ResourceTransport.OpImage placement Resource.program.env env)
    (Resource.raw.take 6084) Input.operations := by
  change List.Forall₂ (ResourceTransport.OpImage placement (fun _ ↦ 0) env)
    (Resource.raw.take 6084) Input.operations
  sys_check_operation_images

#verify_clean images
end FormalRV.Examples.GE2021PreparationShared.Images
