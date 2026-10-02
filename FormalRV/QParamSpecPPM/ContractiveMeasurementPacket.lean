import FormalRV.QParamSpecPPM.SingleZMeasurement
import FormalRV.QParamSpecPPM.ContractiveHRegion
import FormalRV.QParamSpecPPM.ScopedProductionCore
import FormalRV.QParamSpecPPM.RetainedFramePacket

/-! Unit amplification for internal and printed retained-record measurements. Each uses its
own established allocation theorem and the recorded-measurement contraction proof. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ContractiveMeasurementPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamPPM.PauliMeasurementChannel
open FormalRV.QParamPPM.PauliBasisPin
open ScopedProductionCore (Bounds Produced)

theorem packet (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (D M cursor : Nat) (q r : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D) (hr : r.eval env ae < D)
    (hqr : r.eval env ae ≠ cfg.dataOff.eval env ae + q.eval env ae)
    (hD : D ≤ cursor) (hc : cursor ≤ M) (hM : M < dim)
    (hm : cfg.measAnc.eval env ae = M) :
    Packet gs (sf + 1) cfg st st ae dim env (cfg.dataOff.eval env ae) D M cursor cursor
      (.measure q r) (SingleZMeasurement.target q r)
      (measurementCom dim M (r.eval env ae) [⟨cfg.dataOff.eval env ae + q.eval env ae, .z⟩])
      (MeasurementCapsule.command dim (cfg.dataOff.eval env ae + q.eval env ae) (r.eval env ae))
      id 0 1 1 1 := by
  have pk := SingleZMeasurement.packet gs sf cfg st ae dim env D M cursor q r
    hq hr hqr hD hc hM hm
  refine ⟨pk.source, pk.allocated, ContractiveHRegion.of_exact pk.region.to_exact ?_
    (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)⟩
  exact ResourceContraction.recorded_bound dim _ _ (by omega) (by omega) hqr.symm

#verify_clean packet

def readoutTarget (q r : GExpr) : FormalRV.QParamPPM.QParamPPMAST :=
  .app (SingleZMeasurement.target q r) (RetainedFramePacket.Recipe.cif r (.x q)).target

/-- The source readout also corrects the measured wire using its retained record. That
correction is another recorded conditional X, with the two wire roles exchanged. -/
theorem readout (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (D M cursor : Nat) (q r : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D) (hr : r.eval env ae < D)
    (hqr : r.eval env ae ≠ cfg.dataOff.eval env ae + q.eval env ae)
    (hD : D ≤ cursor) (hc : cursor ≤ M) (hM : M < dim)
    (hm : cfg.measAnc.eval env ae = M) :
    Produced gs (sf + 3) cfg st st ae dim env (cfg.dataOff.eval env ae) D M cursor cursor
      (Circ.mzInto q r) (readoutTarget q r) Bounds.exact := by
  have measured := packet gs (sf + 1) cfg st ae dim env D M cursor q r
    hq hr hqr hD hc hM hm
  let correction : RetainedFramePacket.Recipe := .cif r (.x q)
  have corrected := RetainedFramePacket.packet correction gs (sf + 2) cfg st ae dim env
    D M cursor (by simp [correction, RetainedFramePacket.Recipe.depth]) ⟨hr, hq⟩ hD hc hM
  have region := ContractiveHRegion.of_exact corrected.region.to_exact
    (ResourceContraction.recorded_bound dim _ _ (by omega) (by omega) hqr)
    (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  have strengthened : Packet gs (sf + 2) cfg st st ae dim env (cfg.dataOff.eval env ae)
      D M cursor cursor correction.source correction.target
      (correction.command dim (cfg.dataOff.eval env ae) env ae)
      (correction.command dim (cfg.dataOff.eval env ae) env ae) id 0 1 1 1 :=
    ⟨corrected.source, corrected.allocated, region⟩
  refine ⟨Com.useq
    (measurementCom dim M (r.eval env ae) [⟨cfg.dataOff.eval env ae + q.eval env ae, .z⟩])
    (correction.command dim (cfg.dataOff.eval env ae) env ae),
    Com.useq (MeasurementCapsule.command dim (cfg.dataOff.eval env ae + q.eval env ae)
      (r.eval env ae)) (correction.command dim (cfg.dataOff.eval env ae) env ae), id, ?_⟩
  simpa only [Bounds.exact, mul_zero, zero_add, mul_one] using measured.seq strengthened

#verify_clean readoutTarget
#verify_clean readout

def logicalReadoutTarget (q r : GExpr) : FormalRV.QParamPPM.QParamPPMAST :=
  .app (.meas q r) (RetainedFramePacket.Recipe.cif r (.x q)).target

/-- The compiler's internal retained-record node has the same unit bound. It remains
distinct from the printed single-Z node; each route uses its own allocation theorem. -/
theorem logicalReadout (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (D M cursor : Nat) (q r : GExpr)
    (hq : cfg.dataOff.eval env ae + q.eval env ae < D) (hr : r.eval env ae < D)
    (hqr : r.eval env ae ≠ cfg.dataOff.eval env ae + q.eval env ae)
    (hD : D ≤ cursor) (hc : cursor ≤ M) (hM : M < dim) :
    Produced gs (sf + 3) cfg st st ae dim env (cfg.dataOff.eval env ae) D M cursor cursor
      (Circ.mzInto q r) (logicalReadoutTarget q r) Bounds.exact := by
  have measured := MeasurementPacket.packet gs (sf + 1) cfg st ae dim env D M cursor q r
    hq hr hD hc hM
  let correction : RetainedFramePacket.Recipe := .cif r (.x q)
  have corrected := RetainedFramePacket.packet correction gs (sf + 2) cfg st ae dim env
    D M cursor (by simp [correction, RetainedFramePacket.Recipe.depth]) ⟨hr, hq⟩ hD hc hM
  have combined := measured.seq corrected
  have region := combined.region
  simp only [mul_zero, zero_mul, zero_add] at region
  refine ⟨_, _, id, combined.source, combined.allocated,
    ContractiveHRegion.of_exact region.to_exact ?_ (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)⟩
  exact ResourceContraction.seq_bound
    (ResourceContraction.recorded_bound dim _ _ (by omega) (by omega) hqr.symm)
    (ResourceContraction.recorded_bound dim _ _ (by omega) (by omega) hqr)

#verify_clean logicalReadoutTarget
#verify_clean logicalReadout

end FormalRV.QParamSpecPPM.ContractiveMeasurementPacket
