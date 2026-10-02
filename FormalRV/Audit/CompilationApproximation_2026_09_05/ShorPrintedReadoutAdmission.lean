import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadoutAt
import FormalRV.QParamSpecPPM.CertifiedReadoutLoopRules
import FormalRV.QParamSpecPPM.CertifiedCompositionBounds
import FormalRV.QParamSpecPPM.CertifiedFuel

/-! Discharge the actual printed Shor readout conditions from scalar register separation.
Appending this retained call preserves every component of the preceding error bound. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadoutAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation ScopedProductionCore
open ShorPrintedReadout (printedContext)

theorem body_admission (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (env : VarEnv) (ho : "i" ∉ off.freeVars []) (hs : "i" ∉ site.freeVars [])
    (hr : "i" ∉ record.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] ≤ (GExpr.var "rec").eval env [])
    (hout : (GExpr.var "rec").eval env [] + 2 * (GExpr.var "m").eval env [] ≤ D)
    (hanc : D ≤ R + record.eval env []) (hrec : R + record.eval env [] ≤ M)
    (hfit : M < dim) :
    (body dim D R M cmap off site record hs).packet.conditions env := by
  rw [body, CertifiedReadoutLoop.conditions_iff]
  refine ⟨hanc, hrec, hfit, ?_⟩
  intro i hi
  let inner : VarEnv := ("i", i) :: env
  have hoff : off.eval inner [] = off.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree off "i" i env [] ho
  have hrecord : record.eval inner [] = record.eval env [] :=
    FormalRV.QParam.EmbedMap.eval_cons_notFree record "i" i env [] hr
  change i < (GExpr.var "m").eval env [] - 0 at hi
  simp only [nexpr_eval, Nat.zero_add]
  change off.eval inner [] = off.eval env [] ∧
    R + record.eval inner [] = R + record.eval env [] ∧ _
  refine ⟨hoff, by rw [hrecord], ?_⟩
  simp only [ProductionDraft.printedMeasure, printedContext, ShorLocalCallees.context,
    ProductionDraft.Context.cfgAt, ScopedRunIntervals.recordStart]
  change off.eval inner [] + (0 + i) < D ∧
    (GExpr.var "rec").eval env [] + (GExpr.var "m").eval env [] + i < D ∧
    (GExpr.var "rec").eval env [] + (GExpr.var "m").eval env [] + i ≠
      off.eval inner [] + (0 + i) ∧
    D ≤ R + record.eval inner [] ∧ R + record.eval inner [] ≤ M ∧ M < dim ∧ M = M
  rw [hoff, hrecord]
  omega

attribute [local irreducible] body

theorem physical_admission (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (env : VarEnv) (ho : "i" ∉ off.freeVars []) (hs : "i" ∉ site.freeVars [])
    (hr : "i" ∉ record.freeVars [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] ≤ (GExpr.var "rec").eval env [])
    (hout : (GExpr.var "rec").eval env [] + 2 * (GExpr.var "m").eval env [] ≤ D)
    (hanc : D ≤ R + record.eval env []) (hrec : R + record.eval env [] ≤ M)
    (hfit : M < dim) :
    (called dim D R M cmap off site record hs).packet.conditions env := by
  unfold called
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl,
    by qppm_kernel_rfl, by qppm_kernel_rfl, by decide,
    body_admission dim D R M cmap off site record env ho hs hr hdata hout hanc hrec hfit⟩

theorem intervals (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hs : "i" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hs).packet.lo env = R + record.eval env [] ∧
      (called dim D R M cmap off site record hs).packet.hi env = R + record.eval env [] := by
  change (body dim D R M cmap off site record hs).packet.lo env = _ ∧
    (body dim D R M cmap off site record hs).packet.hi env = _
  unfold body
  exact CertifiedReadoutLoop.intervals _ _ _ _ _ _ _ _ _ _ _ _ env

attribute [local irreducible] called

noncomputable def afterPrefix (dim D R M : Nat) {sf tf : Nat} {s : Scope} {a : Cursor}
    {off : GExpr} {src : Circ} {target : QParamPPMAST}
    (lead : CertifiedPacket.Certificate (printedContext dim D R M) sf tf s a off src target)
    (hs : "i" ∉ lead.packet.after.next.freeVars [])
    (he : lead.packet.after.names = []) (hf : 9 ≤ sf) (ht : 128 ≤ tf) :
    CertifiedPacket.Certificate (printedContext dim D R M) sf tf
      lead.packet.after lead.packet.records off ShorStatements.measurePhaseStmt
        ShorPrintedReadoutAt.target :=
  CertifiedPacket.atEntry
    (CertifiedFuel.increase (called dim D R M lead.packet.records.cmap off
      lead.packet.after.next lead.packet.records.base hs) (by qppm_kernel_rfl) hf ht)
    (by cases h : lead.packet.after; simp_all) (by cases lead.packet.records; rfl)

theorem preserves_prefix_bounds (dim D R M : Nat) {sf tf : Nat} {s : Scope} {a : Cursor}
    {off : GExpr} {src : Circ} {target : QParamPPMAST}
    (lead : CertifiedPacket.Certificate (printedContext dim D R M) sf tf s a off src target)
    (hs : "i" ∉ lead.packet.after.next.freeVars [])
    (he : lead.packet.after.names = []) (hf : 9 ≤ sf) (ht : 128 ≤ tf) (env : VarEnv) :
    (CertifiedPacket.seq lead (afterPrefix dim D R M lead hs he hf ht)).packet.bounds env =
      lead.packet.bounds env := by
  apply CertifiedPacket.seq_unit_suffix_bounds
  rw [afterPrefix, CertifiedPacket.atEntry_bounds, CertifiedFuel.increase_bounds]
  exact unit_bounds _ _ _ _ _ _ _ _ _ env

#verify_clean body_admission
#verify_clean physical_admission
#verify_clean intervals
#verify_clean afterPrefix
#verify_clean preserves_prefix_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadoutAt
