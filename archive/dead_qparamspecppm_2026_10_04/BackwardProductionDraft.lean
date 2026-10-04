import FormalRV.QParamSpecPPM.GuardedBackwardLoops
import FormalRV.QParamSpecPPM.GuardedProductionLoopDown
import FormalRV.QParamSpecPPM.SelectedBranchDraft

/-! Strengthen an ordinary generated draft with a backward certificate. Its existing
interface is retained, so specification transport is unchanged. The stronger witness uses
the same source, actual allocated target, guards, and quantitative summaries. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BackwardProductionDraft

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds source_eq sourceCommand)
open FormalRV.QParamSpecPPM.ScopedRunIntervals (recordStart ancStart)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged target)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.GuardedRegionComposition (ReadsOnly)
open FormalRV.QParamSpecPPM.ScopedCallBoundary (sourceBody)

structure Packet (ctx : Context) (sf : Nat) (before after : Cursor) (env : VarEnv)
    (lo hi : Nat) (guards : List Nat) (src : Circ) (out : QParamPPMAST)
    (P S : BaseCom ctx.dim) (J : DensityMat ctx.dim → DensityMat ctx.dim) (b : Bounds) : Prop where
  source : SourceExecution.At ctx.gs sf ctx.ae ctx.dim env 0 src S
  allocated : AllocatedAs ctx.cfg before after ctx.ae ctx.dim env out P
  region : GuardedRegionBackward.Capsule ctx.dim ctx.D (ctx.mb.eval env ctx.ae) ctx.M
    lo hi guards P S J b.error b.targetAmp b.idealAmp b.junkAmp

theorem Packet.forget {ctx : Context} {sf : Nat} {before after : Cursor} {env : VarEnv}
    {lo hi : Nat} {guards : List Nat} {src : Circ} {out : QParamPPMAST}
    {P S : BaseCom ctx.dim} {J : DensityMat ctx.dim → DensityMat ctx.dim} {b : Bounds}
    (h : Packet ctx sf before after env lo hi guards src out P S J b) :
    ScopedGuardedPacket.Packet ctx.gs sf ctx.cfg before after ctx.ae ctx.dim env 0 ctx.D ctx.M
      lo hi guards src out P S J b.error b.targetAmp b.idealAmp b.junkAmp :=
  ⟨h.source, h.allocated, h.region.toCapsule⟩

structure Draft (ctx : Context) (sf : Nat) (st : Cursor) (src : Circ)
    extends GuardedProductionDraft.Draft ctx sf st src where
  backward : ∀ env, conditions env → ∃ P S : BaseCom ctx.dim,
    ∃ J : DensityMat ctx.dim → DensityMat ctx.dim,
      Packet ctx sf st after env (lo env) (hi env) (guards env) src out P S J (bounds env)

noncomputable def run (ctx : Context) (sf : Nat) (st : Cursor) (site : GExpr) (c : Circ) :
    Draft ctx sf st c where
  toDraft := { GuardedProductionDraft.of_plain (ProductionDraft.run ctx sf st (.lit 0) site c) with
    conditions env := (ProductionDraft.run ctx sf st (.lit 0) site c).conditions env ∧
      ancStart ctx.cfg env ctx.ae site + preparationCount (merged c) ≤ ctx.mb.eval env ctx.ae ∧
      ctx.mb.eval env ctx.ae ≤ recordStart ctx.cfg st env ctx.ae
    produced env h := (GuardedProductionDraft.of_plain
      (ProductionDraft.run ctx sf st (.lit 0) site c)).produced env h.1 }
  backward env h := by
    obtain ⟨⟨hf, hc, hb, hda, _, hrm, hm, hdim⟩, har, hr⟩ := h
    obtain ⟨S, _, _, pk⟩ := ScopedCheckedRunBackward.packet ctx.gs sf ctx.pgs
      ((merged c).length+16) ctx.cfg st env ctx.ae ctx.dim ctx.D (ctx.mb.eval env ctx.ae)
      site (.lit 0) [] c hf le_rfl hc hb hda har hr
      (by simpa only [Context.cfg, Context.cfgAt, hm] using hrm)
      (by simpa only [Context.cfg, Context.cfgAt, hm] using hdim)
    refine ⟨_, S, ScopedCheckedRun.junk ctx.cfg st env ctx.ae ctx.dim site c,
      pk.source, pk.allocated, ?_⟩
    have hs : sourceCommand ctx.gs sf ctx.ae ctx.dim env 0 c = S := source_eq pk.source
    simpa only [GuardedProductionDraft.of_plain, ProductionDraft.run,
      ScopedProductionCore.runBounds, hs, Context.cfg, Context.cfgAt,
      nexpr_eval, Nat.zero_add, hm] using GuardedRegionBackward.of_plain pk.region

noncomputable def rz (ctx : Context) (sf : Nat) (st : Cursor) (site q k : GExpr) :
    Draft ctx (sf+1) st (.Rz q k) where
  toDraft := { GuardedProductionDraft.of_plain (ProductionDraft.rz ctx sf st (.lit 0) site q k) with
    conditions env := (ProductionDraft.rz ctx sf st (.lit 0) site q k).conditions env ∧
      ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ recordStart ctx.cfg st env ctx.ae
    produced env h := (GuardedProductionDraft.of_plain
      (ProductionDraft.rz ctx sf st (.lit 0) site q k)).produced env h.1 }
  backward env h := by
    obtain ⟨⟨hq, hD, hr, hM⟩, hfloor, hstart⟩ := h
    have pk := RzTruncationPacket.packet ctx.gs sf ctx.cfg st ctx.ae ctx.dim env ctx.D ctx.M
      (recordStart ctx.cfg st env ctx.ae) q k
      (by simpa only [Context.cfg, Context.cfgAt, nexpr_eval, Nat.zero_add] using hq) hD hr hM
    exact ⟨_, _, id, pk.source, pk.allocated, {
      toCapsule := GuardedRegionComposition.of_plain pk.region
      record_floor := hstart, floor_after_data := hfloor
      preserves_past := fun _ _ _ _ _ hρ ↦ hρ
      command_preserves_past := fun _ _ _ _ _ _ hρ ↦ hρ }⟩

def skip (ctx : Context) (sf : Nat) (st : Cursor) (site : GExpr) :
    Draft ctx (sf+1) st .skip where
  toDraft := { GuardedProductionDraft.of_plain (ProductionDraft.skip ctx sf st (.lit 0) site) with
    conditions env := (ProductionDraft.skip ctx sf st (.lit 0) site).conditions env ∧
      ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ recordStart ctx.cfg st env ctx.ae
    produced env h := (GuardedProductionDraft.of_plain
      (ProductionDraft.skip ctx sf st (.lit 0) site)).produced env h.1 }
  backward env h := ⟨Com.cskip, Com.cskip, id,
    SourceExecution.At.skip ctx.gs sf ctx.ae ctx.dim env 0,
    AllocatedAs.nop ctx.cfg st ctx.ae ctx.dim env,
    GuardedRegionBackward.skip ctx.dim ctx.D _ ctx.M _ h.2.1 h.2.2 h.1.2.1 h.1.2.2⟩

noncomputable def seq {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ}
    (x : Draft ctx sf st a) (y : Draft ctx sf x.after b) : Draft ctx (sf+1) st (.seq a b) where
  toDraft := GuardedProductionDraft.seq x.toDraft y.toDraft
  backward env h := by
    obtain ⟨P, S, J, hx⟩ := x.backward env h.1
    obtain ⟨Q, T, I, hy⟩ := y.backward env h.2.1
    have hr := h.2.2.2
    rw [source_eq hy.source] at hr
    have region := hy.region
    rw [← h.2.2.1] at region
    exact ⟨_, _, _, hx.source.seq hy.source, hx.allocated.app hy.allocated,
      hx.region.seq region hr⟩

noncomputable def cif {ctx : Context} {sf : Nat} {st : Cursor} {body : Circ}
    (r : GExpr) (d : Draft ctx sf st body) : Draft ctx (sf+1) st (.cif r body) where
  toDraft := GuardedProductionDraft.cif r d.toDraft
  backward env h := by
    obtain ⟨P, S, J, hp⟩ := d.backward env h.1
    have hr := h.2.2
    rw [source_eq hp.source] at hr
    refine ⟨_, _, ConditionalCapsule.conditionalJ (r.eval env ctx.ae) J,
      hp.source.cif r, hp.allocated.cond_c r, ?_⟩
    simpa only [GuardedProductionDraft.cif, source_eq hp.source] using hp.region.cif h.2.1 hr

def call {ctx : Context} {sf : Nat} {st : Cursor}
    (name : String) (args : List GExpr) (g : GadgetDef) (pg : PPMGadget)
    (hg : ctx.gs.find name = some g)
    (hp : ctx.compilerGs.find? (fun d ↦ d.name == name) = some pg)
    (d : Draft ctx sf st (sourceBody g args)) :
    Draft ctx (sf+1) st (.call name args MapExpr.idM) where
  toDraft := GuardedProductionDraft.call name args g pg hg hp d.toDraft
  backward env h := by
    obtain ⟨hfwd, _, _, _, hcap, hcalls, hf, hc⟩ := h
    obtain ⟨P, S, J, pk⟩ := d.backward env hc
    exact ⟨P, S, J, SourceScopedSubstitution.call_id args hg hfwd hcap hcalls hf pk.source,
      pk.allocated, pk.region⟩

#verify_clean Packet.forget
#verify_clean run
#verify_clean rz
#verify_clean skip
#verify_clean seq
#verify_clean cif
#verify_clean call

end FormalRV.QParamSpecPPM.BackwardProductionDraft
