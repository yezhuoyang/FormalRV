import FormalRV.QParamPPM.Pauli.PauliMeasurementChannel
import FormalRV.QParamPPM.Pauli.PauliBasisPin
import FormalRV.QParamSpecPPM.ScopedPackets.MeasurementPacket
import FormalRV.QParamSpecPPM.Regions.ApproximateTargetCongruence

/-!
# Printed single-Z measurement as a compiler leaf

This module makes the printed single-Z measurement `target` a reusable compiler leaf. The clean-syndrome
channel theorem supplies exactness (`channel`); the packet exposes address separation and keeps the
source record, allocator cursor and classical map (`allocated`, `packet`). The syndrome is clean again
on return.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SingleZMeasurement

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliLadderChannel
open FormalRV.QParamPPM.PauliMeasurementChannel
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.GateDictionary FormalRV.QParamSpecPPM.Junk
open Matrix

def target (q r : GExpr) : QParamPPMAST := .measP [⟨q, .z, .q⟩] ⟨r, .c⟩

theorem allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (q r : GExpr) :
    AllocatedAs cfg st st ae dim env (target q r)
      (measurementCom dim (cfg.measAnc.eval env ae) (r.eval env ae)
        [⟨cfg.dataOff.eval env ae + q.eval env ae, .z⟩]) := by
  obtain ⟨C, hc, he⟩ := meas_pauli_pin cfg.ancBase cfg.dataOff cfg.measAnc r ae dim env
    [⟨q, .z, .q⟩]
  refine ⟨_, C, rfl, hc, ?_⟩
  simpa only [groundAxis, List.map_cons, List.map_nil, wireOf, nexpr_eval] using! he

theorem channel (dim q M cb : Nat) (hq : q < dim) (hM : M < dim)
    (hMq : M ≠ q) (hcq : cb ≠ q) (hcM : cb ≠ M)
    (ρ : DensityMat dim) (hρ : SuppAt dim M false ρ) :
    c_eval (measurementCom dim M cb [⟨q, .z⟩]) ρ =
      c_eval (MeasurementCapsule.command dim q cb) ρ := by
  rw [measurement_channel_clean dim M cb [⟨q, .z⟩] hM (by simp)
    (by intro f hf; obtain rfl := List.mem_singleton.mp hf; exact hq)
    (by simpa using! hMq) (by simpa using! hcq) hcM ρ hρ]
  simp only [paulis, List.map_cons, List.map_nil, List.reverse_singleton, List.prod_cons,
    List.prod_nil, Matrix.one_mul, Matrix.mul_one, pauliMatrix]
  rw [← proj_eq_halfProj dim q hq true, ← proj_eq_halfProj dim q hq false]
  exact (c_eval_meas_X_conj q cb ρ).symm

theorem packet (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (D M cursor : Nat) (q r : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D) (hr : r.eval env ae < D)
    (hqr : r.eval env ae ≠ cfg.dataOff.eval env ae + q.eval env ae)
    (hD : D ≤ cursor) (hc : cursor ≤ M) (hM : M < dim)
    (hm : cfg.measAnc.eval env ae = M) :
    Packet gs (sf+1) cfg st st ae dim env (cfg.dataOff.eval env ae) D M cursor cursor
      (.measure q r) (target q r)
      (measurementCom dim M (r.eval env ae)
        [⟨cfg.dataOff.eval env ae + q.eval env ae, .z⟩])
      (MeasurementCapsule.command dim (cfg.dataOff.eval env ae + q.eval env ae) (r.eval env ae))
      id 0
      (ExactChannelBounds.factor
        (MeasurementCapsule.command dim (cfg.dataOff.eval env ae + q.eval env ae) (r.eval env ae)))
      (ExactChannelBounds.factor
        (MeasurementCapsule.command dim (cfg.dataOff.eval env ae + q.eval env ae) (r.eval env ae)))
      1 := by
  have hp := MeasurementPacket.packet gs sf cfg st ae dim env D M cursor q r hq hr hD hc hM
  refine ⟨hp.source, ?_, hp.region.target_congr ?_⟩
  · simpa only [hm] using! allocated cfg st ae dim env q r
  · intro ρ hρ
    exact channel dim _ M _ (by omega) hM (by omega) hqr (by omega) ρ
      (hρ M (by simp [RegionComposition.pool]))

#verify_clean allocated
#verify_clean channel
#verify_clean packet

end FormalRV.QParamSpecPPM.SingleZMeasurement
