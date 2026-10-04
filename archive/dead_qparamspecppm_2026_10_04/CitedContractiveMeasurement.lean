import FormalRV.QParamSpecPPM.ContractiveMeasurementPacket
import FormalRV.QParamSpecPPM.CitedPacketDraft
import FormalRV.QParamSpecPPM.ProductionDraftStructure

/-! Retained readout drafts with unit bounds and scalar address conditions. Internal and
printed measurement nodes each have an explicit witness pinning their resolved syntax. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedContractiveMeasurement

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation CitedCallSemantics ScopedProductionCore
open ProductionDraft (Context)
open ScopedRunIntervals (recordStart)

noncomputable def draft (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off q r : GExpr)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names (SingleZMeasurement.target q r) =
      some (SingleZMeasurement.target q r, s1.next, s1.names)) :
    CitedPacketDraft.Draft ctx (sf + 1) tf s0 r0 off
      (.measure q r) (SingleZMeasurement.target q r) where
  after := s1
  records := r0
  lo env := recordStart (ctx.cfgAt off) r0 env ctx.ae
  hi env := recordStart (ctx.cfgAt off) r0 env ctx.ae
  bounds _ := Bounds.exact
  conditions := (ProductionDraft.printedMeasure ctx sf r0 off s0.next q r).conditions
  isExact := true
  error_zero _ _ := rfl
  produced env h := by
    obtain ⟨hq, hr, hqr, hD, hc, hM, hm⟩ := h
    have pk := ContractiveMeasurementPacket.packet ctx.gs sf (ctx.cfgAt off) r0 ctx.ae
      ctx.dim env ctx.D ctx.M (recordStart (ctx.cfgAt off) r0 env ctx.ae) q r
      hq hr hqr hD hc hM hm
    exact ⟨_, _, id, CitedCallPacket.Packet.of_scoped rfl scope pk⟩

theorem bounds_exact (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off q r : GExpr)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names (SingleZMeasurement.target q r) =
      some (SingleZMeasurement.target q r, s1.next, s1.names)) (env : VarEnv) :
    (draft ctx sf tf s0 s1 r0 off q r scope).bounds env = Bounds.exact := rfl

#verify_clean draft
#verify_clean bounds_exact

/-- Complete `mzInto` readout, including its record-controlled correction. -/
noncomputable def readout (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off q r : GExpr)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names
      (ContractiveMeasurementPacket.readoutTarget q r) =
      some (ContractiveMeasurementPacket.readoutTarget q r, s1.next, s1.names)) :
    CitedPacketDraft.Draft ctx (sf + 3) tf s0 r0 off
      (Circ.mzInto q r) (ContractiveMeasurementPacket.readoutTarget q r) where
  after := s1
  records := r0
  lo env := recordStart (ctx.cfgAt off) r0 env ctx.ae
  hi env := recordStart (ctx.cfgAt off) r0 env ctx.ae
  bounds _ := Bounds.exact
  conditions := (ProductionDraft.printedMeasure ctx sf r0 off s0.next q r).conditions
  isExact := true
  error_zero _ _ := rfl
  produced env h := by
    obtain ⟨hq, hr, hqr, hD, hc, hM, hm⟩ := h
    obtain ⟨P, S, J, pk⟩ := ContractiveMeasurementPacket.readout ctx.gs sf (ctx.cfgAt off)
      r0 ctx.ae ctx.dim env ctx.D ctx.M (recordStart (ctx.cfgAt off) r0 env ctx.ae) q r
      hq hr hqr hD hc hM hm
    exact ⟨P, S, J, CitedCallPacket.Packet.of_scoped rfl scope pk⟩

theorem readout_bounds_exact (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off q r : GExpr)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names
      (ContractiveMeasurementPacket.readoutTarget q r) =
      some (ContractiveMeasurementPacket.readoutTarget q r, s1.next, s1.names)) (env : VarEnv) :
    (readout ctx sf tf s0 s1 r0 off q r scope).bounds env = Bounds.exact := rfl

#verify_clean readout
#verify_clean readout_bounds_exact

/-- Readout at the compiler's internal retained-record syntax. -/
noncomputable def logicalReadout (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off q r : GExpr)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names
      (ContractiveMeasurementPacket.logicalReadoutTarget q r) =
      some (ContractiveMeasurementPacket.logicalReadoutTarget q r, s1.next, s1.names)) :
    CitedPacketDraft.Draft ctx (sf + 3) tf s0 r0 off
      (Circ.mzInto q r) (ContractiveMeasurementPacket.logicalReadoutTarget q r) where
  after := s1
  records := r0
  lo env := recordStart (ctx.cfgAt off) r0 env ctx.ae
  hi env := recordStart (ctx.cfgAt off) r0 env ctx.ae
  bounds _ := Bounds.exact
  conditions env := off.eval env ctx.ae + q.eval env ctx.ae < ctx.D ∧
    r.eval env ctx.ae < ctx.D ∧ r.eval env ctx.ae ≠ off.eval env ctx.ae + q.eval env ctx.ae ∧
    ctx.D ≤ recordStart (ctx.cfgAt off) r0 env ctx.ae ∧
    recordStart (ctx.cfgAt off) r0 env ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim
  isExact := true
  error_zero _ _ := rfl
  produced env h := by
    obtain ⟨hq, hr, hqr, hD, hc, hM⟩ := h
    obtain ⟨P, S, J, pk⟩ := ContractiveMeasurementPacket.logicalReadout ctx.gs sf (ctx.cfgAt off)
      r0 ctx.ae ctx.dim env ctx.D ctx.M (recordStart (ctx.cfgAt off) r0 env ctx.ae) q r
      hq hr hqr hD hc hM
    exact ⟨P, S, J, CitedCallPacket.Packet.of_scoped rfl scope pk⟩

#verify_clean logicalReadout

end FormalRV.QParamSpecPPM.CitedContractiveMeasurement
