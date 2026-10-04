import FormalRV.Examples.ScalableResourceBounds.PermutedDecoderBand
import FormalRV.QParamSpecSys.Relocation.RegisterOffset
import FormalRV.QParamSpecSys.Services.IdentityServices

/-! Boundary controls for the universal register-frame rule, plus reuse of an admitted
measurement/decoder program. Each shifted caller must still supply its actual input state. -/
namespace FormalRV.Examples.ScalableResourceBounds.RegisterOffsetControls
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def env : String → Nat := fun _ ↦ 0
def quantum : Reg → Nat := fun _ ↦ 3
def classical : CReg → Nat := fun _ ↦ 37
def single : Site := {reg := .anc, idx := .lit 4}
def inclusive : Site := {single with hi := some (.lit 6)}
def reversed : Site := {single with hi := some (.lit 2)}

theorem fallback_count : Lifetimes.siteKeys env 3 (RegisterOffset.site env quantum single) =
    [(.anc, 7), (.anc, 8), (.anc, 9)] := by decide +kernel

theorem inclusive_count : Lifetimes.siteKeys env 1
    (RegisterOffset.site env quantum inclusive) = [(.anc, 7), (.anc, 8), (.anc, 9)] := by
  decide +kernel

theorem reversed_stays_empty (offset : Reg → Nat) : Lifetimes.siteKeys env 1
    (RegisterOffset.site env offset reversed) = [] := by
  rw [RegisterOffset.site_keys env offset classical]
  rfl

theorem empty_band_stays_empty (offset : CReg → Nat) : Protocol.bandKeys env
    (RegisterOffset.band env offset ⟨.lit 4, .lit 2, .syndrome⟩) = [] := by
  rw [RegisterOffset.band_keys env quantum offset]
  rfl

theorem every_service_weight (timing : SysParams) (parameters : String → Nat)
    (q : Reg → Nat) (c : CReg → Nat) (factories : List VerifiedResources.FactoryFootprint)
    (axis : MachineContract.Axis) (op : SysOp) :
    MachineContract.weight timing parameters axis (RegisterOffset.operation parameters q c op)
      (VerifiedResources.factoryDemand factories) =
    MachineContract.weight timing parameters axis op (VerifiedResources.factoryDemand factories) :=
  (RegisterOffset.image parameters q c op).weight timing factories axis

def relocated := PermutedDecoderBand.raw.map
  (RegisterOffset.operation PermutedDecoderBand.program.env (fun _ ↦ 0) classical)

def localExecution := IdentityTransport.execution
  (RegisterOffset.frameRenaming (fun _ ↦ 0) classical)
  (RegisterOffset.images PermutedDecoderBand.program.env (fun _ ↦ 0) classical
    PermutedDecoderBand.raw)
  (ClockTranslation.ofVerified PermutedDecoderBand.certificate.execution.region)

theorem final_time : TextResourceAudit.completionNs PermutedDecoderBand.timing
    PermutedDecoderBand.program.env relocated = 2600 := by decide +kernel

theorem missing_decoder_offset_refused : Protocol.run PermutedDecoderBand.timing
    PermutedDecoderBand.program.env
    (relocated.take 2 ++ [PermutedDecoderBand.decoder]) (Protocol.initial []) = none := by
  decide +kernel

theorem original_still_checked : WholeTraceSSA.check PermutedDecoderBand.program.env
    PermutedDecoderBand.raw = true := by cbv

theorem relocated_ssa : WholeTraceSSA.check PermutedDecoderBand.program.env relocated = true :=
  RegisterOffset.ssa (fun _ ↦ 0) classical original_still_checked

#verify_clean fallback_count
#verify_clean inclusive_count
#verify_clean reversed_stays_empty
#verify_clean empty_band_stays_empty
#verify_clean every_service_weight
#verify_clean localExecution
#verify_clean final_time
#verify_clean missing_decoder_offset_refused
#verify_clean original_still_checked
#verify_clean relocated_ssa
end FormalRV.Examples.ScalableResourceBounds.RegisterOffsetControls
