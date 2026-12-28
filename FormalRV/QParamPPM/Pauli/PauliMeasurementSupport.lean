import FormalRV.QParamPPM.Pauli.PauliMeasurementChannel
import FormalRV.QParamPPM.Pauli.PauliProductResources

/-!
# Resource support preserved by a recorded Pauli measurement

This module proves `measurement_preserves_resource`: an actual recorded Pauli measurement preserves
the resource support away from its record.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.PauliMeasurementChannel

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliProductResources FormalRV.QParamSpecPPM.Junk

theorem measurement_preserves_resource (dim M r w : Nat) (P : PauliProduct) (hM : M < dim)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hMP : M ∉ P.map PFactor.qubit) (hrP : r ∉ P.map PFactor.qubit) (hrM : r ≠ M)
    (hwP : w ∉ P.map PFactor.qubit) (hrw : r ≠ w)
    (ρ : DensityMat dim) (hρM : SuppAt dim M false ρ) (b : Bool) (hρw : SuppAt dim w b ρ) :
    SuppAt dim w b (c_eval (measurementCom dim M r P) ρ) := by
  rw [measurement_channel_clean dim M r P hM hd hv hMP hrP hrM ρ hρM]
  have hp : ∀ o, SuppAt dim w b (conjBy (halfProj dim (signOf o) (paulis dim P)) ρ) := by
    intro o
    apply suppAt_conjBy _ _ hρw
    exact halfProj_comm_resource dim w P hwP _ o
  exact suppAt_add (suppAt_conjBy _ (pad_comm_proj dim r w hrw _ b) (hp true)) (hp false)

#verify_clean FormalRV.QParamPPM.PauliMeasurementChannel.measurement_preserves_resource

end FormalRV.QParamPPM.PauliMeasurementChannel
