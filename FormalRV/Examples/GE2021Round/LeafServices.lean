import FormalRV.Examples.GE2021Round.LeafInput
import FormalRV.QParamSpecSys.Services.ServiceSweepAssembly

/-! Each local service proof uses the unchanged machine instruction weights. Compact
nonzero claims are cached as data and equated to their source projection before admission. -/
namespace FormalRV.Examples.GE2021Round.LeafServices
open FormalRV.System.SysProg QParamSpecSys Resource LeafInput MachineContract
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def profile : GadgetServices.Profile := ⟨12, 0, 0, 12, 12, 18⟩
def parent : GadgetServices.Reservation := ⟨0, 353800, profile⟩
def originalClaims (axis : Axis) := ServiceSweep.nonzero
  (ServiceSweep.windows (weight timing program.env axis
    (extra := VerifiedResources.factoryDemand factories))
    (traceWindows timing program.env leafOps))

sys_service_claims gates := originalClaims .gates
sys_service_claims factories := originalClaims .factories
sys_service_claims decoders := originalClaims .decoders
sys_service_claims classical := originalClaims .classical
sys_service_claims routing := originalClaims .routing
sys_service_claims ancilla := originalClaims .ancilla

def claims : Axis → List ServiceSweep.Claim
  | .gates => gates
  | .factories => factories
  | .decoders => decoders
  | .classical => classical
  | .routing => routing
  | .ancilla => ancilla

theorem claims_exact (axis : Axis) : originalClaims axis = claims axis := by
  cases axis <;> rfl

theorem runs (axis : Axis) : ServiceSweep.run (profile.capacity axis) (claims axis) 0 [] = true := by
  cases axis <;> decide +kernel

theorem admitted : GadgetServices.check timing program.env
    (VerifiedResources.factoryDemand Resource.factories) parent leafOps = true := by
  rw [← ServiceSweepAdmission.gadget_eq]
  rw [ServiceSweepAdmission.gadget, Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  apply List.all_eq_true.mpr
  intro axis _
  rw [ServiceSweep.check, Bool.or_eq_true]
  left
  change ServiceSweep.run (profile.capacity axis) (originalClaims axis) 0 [] = true
  rw [claims_exact]
  exact runs axis

#verify_clean claims_exact
#verify_clean runs
#verify_clean admitted
end FormalRV.Examples.GE2021Round.LeafServices
