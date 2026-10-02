import FormalRV.Examples.Grover.CCXNamedAllocation
import FormalRV.Examples.Grover.CCXNamedSyntax

set_option autoImplicit false

namespace FormalRV.Examples.Grover.CCXAllocated

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation

theorem artifact_allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (diffusion : Bool) (which : Fin 4) :
    AllocatedAs cfg st (after cfg st (CCXLayout.record diffusion which)) ae dim env
      (CCXLayout.block diffusion which)
      (CCXCompact.command cfg st env ae dim (CCXLayout.firstSite diffusion which)
        (CCXLayout.controlA which) (CCXLayout.controlB which) (CCXLayout.target which)) := by
  apply AllocatedAs.of_appPieces
  rw [CCXLayout.appPieces_eq,CCXNamedSyntax.artifact_pin]
  exact named_allocated cfg st ae dim env _ _ _ _ _ _
    (fun i hi => CCXLayout.site_eval diffusion which i hi env ae)
    (fun i hi j hj hij => CCXLayout.record_ne diffusion which i j hi hj hij)

#verify_clean FormalRV.Examples.Grover.CCXAllocated.named_allocated
#verify_clean FormalRV.Examples.Grover.CCXAllocated.artifact_allocated
#verify_clean FormalRV.Examples.Grover.CCXAllocated.after_base

end FormalRV.Examples.Grover.CCXAllocated
