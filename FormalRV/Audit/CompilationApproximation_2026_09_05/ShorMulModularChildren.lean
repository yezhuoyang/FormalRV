import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulFinalCopyEntry
import FormalRV.QParamSpecPPM.CertifiedPacketGrouping

/-! Attach each child's semantic and layout proofs once for compositional parent compilation. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularChildren

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ToCirc

noncomputable def first (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  CertifiedPacket.ofSummaries
    (ShorMultiplicationCondAddEntry.called dim D R M cmap off site record hb hk)
    (ShorMultiplicationCondAddEntry.scope cmap site hb hk)
    (ShorMultiplicationCondAddEntry.allocation dim D R M cmap off site record hb hk)
    (ShorMultiplicationCondAddEntry.exits_match dim D R M cmap off site record hb hk).1
    (ShorMultiplicationCondAddEntry.exits_match dim D R M cmap off site record hb hk).2

noncomputable def second (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  let p := ShorMultiplicationCompareEntry.prior dim D R M cmap off site record hb hk
  let hb' := ShorMultiplicationCompareEntry.prior_site_free dim D R M cmap off site record hb hk
    "b" (by decide) hb
  let hk' := ShorMultiplicationCompareEntry.prior_site_free dim D R M cmap off site record hb hk
    "k" (by decide) hk
  CertifiedPacket.ofSummaries
    (ShorMultiplicationCompareEntry.calledAfter dim D R M cmap off site record hb hk)
    (ShorMultiplicationCompareEntry.scope p.records.cmap p.after.next hb' hk')
    (ShorMultiplicationCompareEntry.allocation dim D R M p.records.cmap off
      p.after.next p.records.base hb' hk')
    (ShorMultiplicationCompareEntry.exits_match dim D R M p.records.cmap off
      p.after.next p.records.base hb' hk').1
    (ShorMultiplicationCompareEntry.exits_match dim D R M p.records.cmap off
      p.after.next p.records.base hb' hk').2

noncomputable def third (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  let p := ShorMultiplicationSubtractEntry.prior dim D R M cmap off site record hb hk
  let hb' := ShorMultiplicationSubtractEntry.prior_site_free dim D R M cmap off site record hb hk
    "b" (by decide) hb
  let hk' := ShorMultiplicationSubtractEntry.prior_site_free dim D R M cmap off site record hb hk
    "k" (by decide) hk
  CertifiedPacket.ofSummaries
    (ShorMultiplicationSubtractEntry.calledAfter dim D R M cmap off site record hb hk)
    (ShorMultiplicationSubtractEntry.scope p.records.cmap p.after.next hb' hk')
    (ShorMultiplicationSubtractEntry.allocation dim D R M p.records.cmap off
      p.after.next p.records.base hb' hk')
    (ShorMultiplicationSubtractEntry.exits_match dim D R M p.records.cmap off
      p.after.next p.records.base hb' hk').1
    (ShorMultiplicationSubtractEntry.exits_match dim D R M p.records.cmap off
      p.after.next p.records.base hb' hk').2

noncomputable def fourth (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  let p := ShorMulCtrlCompareEntry.prior dim D R M cmap off site record hb hk
  let hb' := ShorMulCtrlCompareEntry.prior_site_free dim D R M cmap off site record hb hk
    "b" (by decide) hb
  let hk' := ShorMulCtrlCompareEntry.prior_site_free dim D R M cmap off site record hb hk
    "k" (by decide) hk
  CertifiedPacket.ofSummaries
    (ShorMulCtrlCompareEntry.calledAfter dim D R M cmap off site record hb hk)
    (ShorMulCtrlCompareEntry.scope p.records.cmap p.after.next hb' hk')
    (ShorMulCtrlCompareEntry.allocation dim D R M p.records.cmap off
      p.after.next p.records.base hb' hk')
    (ShorMulCtrlCompareEntry.exits_match dim D R M p.records.cmap off
      p.after.next p.records.base hb' hk').1
    (ShorMulCtrlCompareEntry.exits_match dim D R M p.records.cmap off
      p.after.next p.records.base hb' hk').2

#verify_clean first
#verify_clean second
#verify_clean third
#verify_clean fourth

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularChildren
