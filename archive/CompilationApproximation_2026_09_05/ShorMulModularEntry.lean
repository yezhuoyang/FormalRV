import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularChildren

/-! Guarded modular addition at arbitrary expression entries. Every child consumes the actual
previous exit, and both exposed copies use the proved contractive run constructor. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ToCirc ScopedProductionCore
open ShorLocalCallees (context)

noncomputable def prior (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMulCtrlCompareEntry.calledAfter dim D R M cmap off site record hb hk

noncomputable def copy (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 25 139
      (prior dim D R M cmap off site record hb hk).after
      (prior dim D R M cmap off site record hb hk).records off
      ShorMultiplicationModular.copySource ShorMultiplicationModular.copyTarget :=
  ShorMulFinalCopyEntry.draft dim D R M
    (prior dim D R M cmap off site record hb hk).records.cmap off
    (prior dim D R M cmap off site record hb hk).after.next
    (prior dim D R M cmap off site record hb hk).records.base

noncomputable def copyCertificate (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  let p := prior dim D R M cmap off site record hb hk
  ShorMulFinalCopyEntry.certificate dim D R M p.records.cmap off p.after.next p.records.base

noncomputable def workCertificate (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  CertifiedPacket.seqFourRightSuffix
    (ShorMulModularChildren.first dim D R M cmap off site record hb hk)
    (ShorMulModularChildren.second dim D R M cmap off site record hb hk)
    (ShorMulModularChildren.third dim D R M cmap off site record hb hk)
    (ShorMulModularChildren.fourth dim D R M cmap off site record hb hk)
    (copyCertificate dim D R M cmap off site record hb hk)

noncomputable def work (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 29 140
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationModular.workSource ShorMultiplicationModular.workTarget :=
  (workCertificate dim D R M cmap off site record hb hk).packet

def empty (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :=
  CitedPacketDraft.ofDraft (CitedCallDraft.skip (context dim D R M) 28 139
    ⟨site, []⟩ ⟨record, cmap⟩ off)

def emptyCertificate (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 29 140 ⟨site, []⟩ ⟨record, cmap⟩
      off .skip .nop where
  packet := empty dim D R M cmap off site record
  out := .nop
  circ := .skip
  width := .lit 0
  scope_eq := by qppm_kernel_rfl
  allocated := by qppm_kernel_rfl
  width_eq := rfl

noncomputable def bodyCertificate (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  CertifiedPacket.ite ShorMultiplicationModular.guard
    (emptyCertificate dim D R M cmap off site record)
    (workCertificate dim D R M cmap off site record hb hk)

noncomputable def body (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 30 141
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationModular.source ShorMultiplicationModular.target :=
  (bodyCertificate dim D R M cmap off site record hb hk).packet

theorem source_pin : ShorMultiplicationModular.source =
    ScopedCallBoundary.sourceBody ShorModAdd.caller ShorMultiplication.addArgs := by
  qppm_kernel_rfl

theorem target_pin (site : GExpr) : ShorMultiplicationModular.target =
    ScopedCallBoundary.targetBody ShorModAdd.targetCaller ShorMultiplication.addArgs site := by
  qppm_kernel_rfl

noncomputable def calledCertificate (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 31 142
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplication.addSource ShorMultiplication.addTarget :=
  CertifiedPacket.callWithEntryBodies (g := ShorModAdd.caller) (pg := ShorModAdd.targetCaller)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (bodyCertificate dim D R M cmap off site record hb hk)
    rfl rfl source_pin (target_pin site)

noncomputable def called (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) 31 142
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplication.addSource ShorMultiplication.addTarget :=
  (calledCertificate dim D R M cmap off site record hb hk).packet

/-- The joint construction preserves the entire previous semantic packet, including conditions. -/
theorem work_compatible (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    work dim D R M cmap off site record hb hk =
      CitedPacketDraft.seqFourRightSuffix
        (ShorMultiplicationCondAddEntry.called dim D R M cmap off site record hb hk)
        (ShorMultiplicationCompareEntry.calledAfter dim D R M cmap off site record hb hk)
        (ShorMultiplicationSubtractEntry.calledAfter dim D R M cmap off site record hb hk)
        (prior dim D R M cmap off site record hb hk)
        (copy dim D R M cmap off site record hb hk) := by
  qppm_kernel_rfl

theorem work_bounds (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (work dim D R M cmap off site record hb hk).bounds env = Bounds.exact := by
  change ((ShorMultiplicationCondAddEntry.called dim D R M cmap off site record hb hk).bounds
    env).seq (((ShorMultiplicationCompareEntry.calledAfter
      dim D R M cmap off site record hb hk).bounds env).seq
        (((ShorMultiplicationSubtractEntry.calledAfter
          dim D R M cmap off site record hb hk).bounds env).seq
            (((prior dim D R M cmap off site record hb hk).bounds env).seq Bounds.exact))) = _
  rw [ShorMultiplicationCondAddEntry.bounds_exact,
    ShorMultiplicationCompareEntry.calledAfter_bounds,
    ShorMultiplicationSubtractEntry.calledAfter_bounds]
  change Bounds.exact.seq (Bounds.exact.seq (Bounds.exact.seq
    (((ShorMulCtrlCompareEntry.calledAfter dim D R M cmap off site record hb hk).bounds env).seq
      Bounds.exact))) = _
  rw [ShorMulCtrlCompareEntry.calledAfter_bounds]
  simp only [Bounds.exact_seq]

theorem bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hb hk).bounds env = Bounds.exact := by
  change (if ShorMultiplicationModular.guard.eval env (context dim D R M).ae
    then Bounds.exact else (work dim D R M cmap off site record hb hk).bounds env) = _
  rw [work_bounds]
  split <;> rfl

theorem restores_map (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (called dim D R M cmap off site record hb hk).records.cmap = cmap := rfl

noncomputable def scope (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 142
      ⟨site, []⟩ ShorMultiplication.addTarget :=
  (calledCertificate dim D R M cmap off site record hb hk).scopeSummary

noncomputable def allocation (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off) ⟨record, cmap⟩
      (scope dim D R M cmap off site record hb hk).out :=
  (calledCertificate dim D R M cmap off site record hb hk).allocationSummary

theorem exits_match (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (scope dim D R M cmap off site record hb hk).after =
      (called dim D R M cmap off site record hb hk).after ∧
    (allocation dim D R M cmap off site record hb hk).after =
      (called dim D R M cmap off site record hb hk).records :=
  ⟨CertifiedPacket.scope_exit (calledCertificate dim D R M cmap off site record hb hk),
    CertifiedPacket.record_exit (calledCertificate dim D R M cmap off site record hb hk)⟩

theorem allocation_map (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (allocation dim D R M cmap off site record hb hk).after.cmap = cmap := rfl

#verify_clean copyCertificate
#verify_clean workCertificate
#verify_clean emptyCertificate
#verify_clean bodyCertificate
#verify_clean calledCertificate
#verify_clean scope
#verify_clean allocation
#verify_clean exits_match
#verify_clean allocation_map

#verify_clean prior
#verify_clean copy
#verify_clean work
#verify_clean empty
#verify_clean body
#verify_clean source_pin
#verify_clean target_pin
#verify_clean called
#verify_clean work_compatible
#verify_clean work_bounds
#verify_clean bounds_exact
#verify_clean restores_map

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularEntry
