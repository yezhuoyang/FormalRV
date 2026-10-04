import FormalRV.Examples.GE2021PreparationShared.EncoderInput
import FormalRV.QParamSpecSys.Services.ServiceSweepAssembly

/-! All service axes of the actual encoder, checked once by the canonical sweep.
Changing machine capacities reuses this demand profile; latency changes must be rechecked. -/
namespace FormalRV.Examples.GE2021PreparationShared.EncoderServices
open FormalRV.System.SysProg QParamSpecSys EncoderInput MachineContract
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false

def profile : GadgetServices.Profile := ⟨12, 0, 0, 0, 12, 0⟩
def parent : GadgetServices.Reservation := ⟨36800, 1735720, profile⟩
def originalClaims (axis : Axis) := ServiceSweep.nonzero
  (ServiceSweep.windows (weight Input.timing env axis (extra := VerifiedResources.factoryDemand []))
    (traceWindows Input.timing env operations))
sys_service_claims gates := originalClaims .gates
sys_service_claims factories := originalClaims .factories
sys_service_claims decoders := originalClaims .decoders
sys_service_claims classical := originalClaims .classical
sys_service_claims routing := originalClaims .routing
sys_service_claims ancilla := originalClaims .ancilla
def claims : Axis → List ServiceSweep.Claim
  | .gates => gates | .factories => factories | .decoders => decoders
  | .classical => classical | .routing => routing | .ancilla => ancilla
theorem claims_exact (axis : Axis) : originalClaims axis = claims axis := by cases axis <;> rfl
theorem runs (axis : Axis) : ServiceSweep.run (profile.capacity axis) (claims axis) 0 [] = true := by
  cases axis <;> decide +kernel

theorem admitted : GadgetServices.check Input.timing env (VerifiedResources.factoryDemand []) parent operations = true := by
  rw [← ServiceSweepAdmission.gadget_eq, ServiceSweepAdmission.gadget, Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  apply List.all_eq_true.mpr
  intro axis _
  rw [ServiceSweep.check, Bool.or_eq_true]
  left
  change ServiceSweep.run (profile.capacity axis) (originalClaims axis) 0 [] = true
  rw [claims_exact]
  exact runs axis

theorem windows : ∀ op ∈ operations,
    36800 ≤ op.startAt.toNs env ∧
    op.startAt.toNs env + opHoldNsAt Input.timing env op.kind ≤ 1735720 := by
  have intervals := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp admitted).1).2
  intro op member
  exact of_decide_eq_true (List.all_eq_true.mp intervals _ (List.mem_map.mpr ⟨op, member, rfl⟩))

#verify_clean claims_exact
#verify_clean runs
#verify_clean admitted
#verify_clean windows
end FormalRV.Examples.GE2021PreparationShared.EncoderServices
