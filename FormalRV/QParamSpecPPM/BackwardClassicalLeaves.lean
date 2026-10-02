import FormalRV.QParamSpecPPM.BackwardProductionDraft
import FormalRV.QParamSpecPPM.GuardedBackwardIdentity

/-! Reuse the proved measurement and locally applied Pauli-frame leaves in the backward
producer. Public-record SSA remains a separate source/target admission obligation. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BackwardProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedRunIntervals (recordStart)

noncomputable def measure (ctx : Context) (sf : Nat) (st : Cursor) (site q r : GExpr) :
    Draft ctx (sf+1) st (.measure q r) where
  toDraft := { GuardedProductionDraft.of_plain (ProductionDraft.measure ctx sf st (.lit 0) site q r) with
    conditions env := (ProductionDraft.measure ctx sf st (.lit 0) site q r).conditions env ∧
      ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ recordStart ctx.cfg st env ctx.ae
    produced env h := (GuardedProductionDraft.of_plain
      (ProductionDraft.measure ctx sf st (.lit 0) site q r)).produced env h.1 }
  backward env h := by
    obtain ⟨⟨hq, hr, hD, hc, hM⟩, hfloor, hstart⟩ := h
    have pk := MeasurementPacket.packet ctx.gs sf ctx.cfg st ctx.ae ctx.dim env ctx.D ctx.M
      (recordStart ctx.cfg st env ctx.ae) q r
      (by simpa only [Context.cfg, Context.cfgAt, nexpr_eval, Nat.zero_add] using hq) hr hD hc hM
    exact ⟨_, _, id, pk.source, pk.allocated,
      GuardedRegionBackward.of_exact_id (GuardedRegionComposition.of_plain pk.region)
        hfloor hstart⟩

noncomputable def printedMeasure (ctx : Context) (sf : Nat) (st : Cursor) (site q r : GExpr) :
    Draft ctx (sf+1) st (.measure q r) where
  toDraft := { GuardedProductionDraft.of_plain
      (ProductionDraft.printedMeasure ctx sf st (.lit 0) site q r) with
    conditions env := (ProductionDraft.printedMeasure ctx sf st (.lit 0) site q r).conditions env ∧
      ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ recordStart ctx.cfg st env ctx.ae
    produced env h := (GuardedProductionDraft.of_plain
      (ProductionDraft.printedMeasure ctx sf st (.lit 0) site q r)).produced env h.1 }
  backward env h := by
    obtain ⟨⟨hq, hr, hqr, hD, hc, hM, hm⟩, hfloor, hstart⟩ := h
    have pk := SingleZMeasurement.packet ctx.gs sf ctx.cfg st ctx.ae ctx.dim env ctx.D ctx.M
      (recordStart ctx.cfg st env ctx.ae) q r
      (by simpa only [Context.cfg, Context.cfgAt, nexpr_eval, Nat.zero_add] using hq) hr
      (by simpa only [Context.cfg, Context.cfgAt, nexpr_eval, Nat.zero_add] using hqr) hD hc hM hm
    exact ⟨_, _, id, pk.source, pk.allocated,
      GuardedRegionBackward.of_exact_id (GuardedRegionComposition.of_plain pk.region)
        hfloor hstart⟩

noncomputable def retainedFrame (ctx : Context) (sf : Nat) (st : Cursor) (site : GExpr)
    (r : RetainedFramePacket.Recipe) : Draft ctx sf st r.source where
  toDraft := { GuardedProductionDraft.of_plain
      (ProductionDraft.retainedFrame ctx sf st (.lit 0) site r) with
    conditions env := (ProductionDraft.retainedFrame ctx sf st (.lit 0) site r).conditions env ∧
      ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ recordStart ctx.cfg st env ctx.ae
    produced env h := (GuardedProductionDraft.of_plain
      (ProductionDraft.retainedFrame ctx sf st (.lit 0) site r)).produced env h.1 }
  backward env h := by
    obtain ⟨⟨hf, hw, hD, hc, hM⟩, hfloor, hstart⟩ := h
    have pk := RetainedFramePacket.packet r ctx.gs sf ctx.cfg st ctx.ae ctx.dim env ctx.D ctx.M
      (recordStart ctx.cfg st env ctx.ae) hf hw hD hc hM
    exact ⟨_, _, id, pk.source, pk.allocated,
      GuardedRegionBackward.of_exact_id (GuardedRegionComposition.of_plain pk.region)
        hfloor hstart⟩

#verify_clean measure
#verify_clean printedMeasure
#verify_clean retainedFrame

end FormalRV.QParamSpecPPM.BackwardProductionDraft
