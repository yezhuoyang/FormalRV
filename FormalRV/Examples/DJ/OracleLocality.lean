import FormalRV.Examples.DJ.OracleResources

/-! Matrix-locality for the oracle resource channel, used by exact Writer projection
transport as well as the retained-data frame theorem. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.OracleResources

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Examples.DJ.OracleCompilerCertificate FormalRV.Examples.DJ.OracleLoopCertificate

theorem cell_local (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k : Nat) (hk : k < nval env ae)
    (U : Square dim) (hU : ∀ w, AB ≤ w → CommutesAt U w) :
    ResourceLocal U (J env ae dim AB MB M k) := by
  unfold J
  split
  · apply CXCompilerCertificate.junk_resourceLocal
    intro p hp w hw
    have hw' := private_region env ae AB MB M k p w hk hp hw
    have hAR := h.anc_before
    exact hU w (by omega)
  · intro ρ; rfl

theorem resource_local (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M)
    (U : Square dim) (hU : ∀ w, AB ≤ w → CommutesAt U w) :
    ResourceLocal U (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id) :=
  JunkFoldSupport.resource_local U _ _
    (fun k hk => cell_local env ae dim AB MB M h k (List.mem_range.mp hk) U hU)
    id (fun _ => rfl)

end FormalRV.Examples.DJ.OracleResources

#verify_clean FormalRV.Examples.DJ.OracleResources.cell_local
#verify_clean FormalRV.Examples.DJ.OracleResources.resource_local
