import FormalRV.QParamSpecPPM.CertifiedPacketRun

/-! Printed coherent runs retain their proved unit amplification. Normalization applies only
inside a checked run; enclosing loop layouts are constructed from the normalized body itself.
Both semantic and unconditional allocation witnesses use the existing allocator theorem. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedNormalizedRun

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open ContextualAllocation CitedCallSemantics ScopedProductionCore
open ProductionDraft (Context)
open ScopedCheckedRun (merged target)

noncomputable def draft (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off site : GExpr) (src : Circ) (printed : QParamPPMAST)
    (closed : callFree printed = true)
    (fragment : AllocatedNormalization.runFragment (target site src) = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names printed =
      some (DJTransport.normApp (target site src), s1.next, s1.names)) :
    CitedPacketDraft.Draft ctx sf tf s0 r0 off src printed where
  after := s1
  records := (ProductionDraft.run ctx sf r0 off site src).after
  lo := (ProductionDraft.run ctx sf r0 off site src).lo
  hi := (ProductionDraft.run ctx sf r0 off site src).hi
  bounds _ := Bounds.exact
  conditions := (ProductionDraft.run ctx sf r0 off site src).conditions
  isExact := true
  error_zero _ _ := rfl
  produced env h := by
    obtain ⟨hf, hc, hb, hda, har, hrm, hm, hdim⟩ := h
    obtain ⟨P, S, J, hp⟩ := PrimitiveRunPacket.produce ctx.gs sf (ctx.cfgAt off) r0 ctx.ae
      ctx.dim ctx.D env site src hf hc hb hda har
      (by simpa only [Context.cfgAt, hm] using hrm)
      (by simpa only [Context.cfgAt, hm] using hdim)
    have normalized := AllocatedNormalization.normApp fragment hp.allocated
    refine ⟨P, S, J, ?_⟩
    simpa only [ProductionDraft.run, Context.cfgAt, hm] using
      CitedCallPacket.Packet.of_scoped (b := Bounds.exact) closed scope
        ⟨hp.source, normalized, hp.region⟩

theorem allocation_exists (cfg : Placement) (before : Cursor) (site : GExpr) (src : Circ)
    (backend : ScopedCheckedRunIntervals.backendCheck src = true)
    (fragment : AllocatedNormalization.runFragment (target site src) = true) :
    ∃ c, ToCirc.allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      before.base before.cmap (DJTransport.normApp (target site src)) =
        some (c, (PrimitiveRunAllocation.after cfg before (merged src)).base,
          (PrimitiveRunAllocation.after cfg before (merged src)).cmap) := by
  have allocated := ScopedRunAllocation.allocated cfg before [] [] 0
    site (merged src) (ScopedCheckedRunIntervals.backend_checked src backend)
  obtain ⟨c, _, ha, _, _⟩ := AllocatedNormalization.normApp fragment allocated
  exact ⟨c, ha⟩

noncomputable def allocation (cfg : Placement) (before : Cursor) (site : GExpr) (src : Circ)
    (backend : ScopedCheckedRunIntervals.backendCheck src = true)
    (fragment : AllocatedNormalization.runFragment (target site src) = true) :
    CitedAllocationSummary.Summary cfg before (DJTransport.normApp (target site src)) where
  circ := Classical.choose (allocation_exists cfg before site src backend fragment)
  after := PrimitiveRunAllocation.after cfg before (merged src)
  allocation := Classical.choose_spec (allocation_exists cfg before site src backend fragment)

noncomputable def certificate {ctx sf tf s0 r0 off src printed} (site : GExpr)
    (s : CitedScopeSummary.Summary ctx.pgs tf s0 printed)
    (closed : callFree printed = true)
    (shape : DJTransport.normApp (target site src) = s.out)
    (backend : ScopedCheckedRunIntervals.backendCheck src = true)
    (fragment : AllocatedNormalization.runFragment (target site src) = true) :
    CertifiedPacket.Certificate ctx sf tf s0 r0 off src printed where
  packet := draft ctx sf tf s0 s.after r0 off site src printed closed fragment
    (by rw [shape]; exact s.scope)
  out := s.out
  circ := (allocation (ctx.cfgAt off) r0 site src backend fragment).circ
  width := s.records
  scope_eq := s.scope
  allocated := by
    simpa only [shape] using
      (allocation (ctx.cfgAt off) r0 site src backend fragment).allocation
  width_eq := s.width

theorem bounds_exact {ctx : Context} {sf tf : Nat} {s0 : Scope} {r0 : Cursor}
    {off : GExpr} {src : Circ} {printed : QParamPPMAST} (site : GExpr)
    (s : CitedScopeSummary.Summary ctx.pgs tf s0 printed)
    (closed : callFree printed = true)
    (shape : DJTransport.normApp (target site src) = s.out)
    (backend : ScopedCheckedRunIntervals.backendCheck src = true)
    (fragment : AllocatedNormalization.runFragment (target site src) = true) (env : VarEnv) :
    (certificate (sf := sf) (r0 := r0) (off := off) site s closed shape
      backend fragment).packet.bounds env = Bounds.exact := rfl

#verify_clean draft
#verify_clean allocation_exists
#verify_clean allocation
#verify_clean certificate
#verify_clean bounds_exact

end FormalRV.QParamSpecPPM.CertifiedNormalizedRun
