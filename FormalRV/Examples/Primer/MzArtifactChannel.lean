import FormalRV.Examples.Primer.MzPPMSpecSat
import FormalRV.QParamPPM.Pauli.PauliMeasurementChannel
import FormalRV.QParamSpecPPM.Capsules.MeasurementCapsule
import FormalRV.QParamSpecPPM.ScopedPackets.SingleZMeasurement

/-!
# Channel of the printed single-Z measurement in the Primer

This module shows that the printed single-Z PPM measurement uses a clean syndrome wire and that its
actual parity circuit has the same channel as the raw source measurement (`measurement_z_channel`).
Applying the local X frame then gives the source's recorded measurement/reset command, on arbitrary
entangled spectator states (`printed_channel`).
-/

set_option autoImplicit false

namespace FormalRV.Examples.Primer.MzArtifactChannel

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliLadderChannel FormalRV.QParamPPM.PauliMeasurementChannel
open FormalRV.QParamSpecPPM.GateDictionary FormalRV.QParamSpecPPM.Junk
open Matrix

theorem measurement_z_channel (dim q M cb : Nat) (hq : q < dim) (hM : M < dim)
    (hMq : M ≠ q) (hcq : cb ≠ q) (hcM : cb ≠ M)
    (ρ : DensityMat dim) (hρ : SuppAt dim M false ρ) :
    c_eval (measurementCom dim M cb [⟨q, .z⟩]) ρ =
      c_eval (FormalRV.QParamSpecPPM.MeasurementCapsule.command dim q cb) ρ :=
  FormalRV.QParamSpecPPM.SingleZMeasurement.channel dim q M cb hq hM hMq hcq hcM ρ hρ

theorem printed_channel (dim q M cb : Nat) (hq : q < dim) (hM : M < dim)
    (hMq : M ≠ q) (hcq : cb ≠ q) (hcM : cb ≠ M)
    (ρ : DensityMat dim) (hρ : SuppAt dim M false ρ) :
    c_eval (mzComC dim q M cb) ρ = c_eval (mzIntoComC dim q cb) ρ := by
  have hrep : c_eval (mzComC dim q M cb) ρ =
      c_eval (Com.meas cb (Com.embedU (BaseUCom.X q)) Com.cskip)
        (c_eval (measurementCom dim M cb [⟨q, .z⟩]) ρ) := by
    simp only [mzComC, measurementCom, basisPreCom, basisPostCom, preCom, postCom,
      recordedParityCom, ladderCom, List.foldl_cons, List.foldl_nil,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      c_eval_useq_rw, c_eval_skip_rw, c_eval_meas]
  rw [hrep, measurement_z_channel dim q M cb hq hM hMq hcq hcM ρ hρ]
  rfl

#verify_clean FormalRV.Examples.Primer.MzArtifactChannel.measurement_z_channel
#verify_clean FormalRV.Examples.Primer.MzArtifactChannel.printed_channel

end FormalRV.Examples.Primer.MzArtifactChannel
