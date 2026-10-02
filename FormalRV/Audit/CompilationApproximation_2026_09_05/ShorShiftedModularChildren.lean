import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularEntries
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularGround
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFinalCopyOutputs
import FormalRV.QParamSpecPPM.CertifiedExplicitExits
import FormalRV.QParamSpecPPM.CertifiedFuel
import FormalRV.QParamSpecPPM.CertifiedPacketGrouping

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] ShorShiftedCondAdd.called ShorShiftedCompare.called
  ShorShiftedSubtract.called ShorShiftedCtrlCompare.called ShorShiftedFinalCopy.certificate
attribute [local irreducible] records1 records2 records3 records4


noncomputable def first (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 34 142
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!condAdd" (ShorShiftedCondAdd.args value) MapExpr.idM)
      (.call "!ctl!condAdd" (ShorShiftedCondAdd.args value) MapExpr.idM) :=
  let s := site
  let r : ContextualAllocation.Cursor := ⟨record, cmap⟩
  let hb' := hb
  let hk' := hk
  let c := ShorShiftedCondAdd.called value dim D R M r.cmap off s r.base hv hb' hk'
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 34) (tf' := 142) c
      (ShorShiftedModularGround.addition dim D R M _) (by decide) (by decide))
    (ShorShiftedCondAdd.finalScope s) (records1 dim D R M cmap off record)
    (ShorShiftedCondAdd.exits value dim D R M r.cmap off s r.base hv hb' hk').1
    (by simpa only [records1] using
      (ShorShiftedCondAdd.exits value dim D R M r.cmap off s r.base hv hb' hk').2)

#verify_clean first


noncomputable def second (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 33 141
      ⟨(site1 site), []⟩ (records1 dim D R M cmap off record) off
      (.call "!ctl!compareConst" (ShorShiftedCompare.args value) MapExpr.idM)
      (.call "!ctl!compareConst" (ShorShiftedCompare.args value) MapExpr.idM) :=
  let s := site1 site
  let r := records1 dim D R M cmap off record
  let hb' := site1_fresh "b" site (by decide) hb
  let hk' := site1_fresh "k" site (by decide) hk
  let c := ShorShiftedCompare.called value dim D R M r.cmap off s r.base hv hb' hk'
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 33) (tf' := 141) c
      (ShorShiftedModularGround.comparison dim D R M _) (by decide) (by decide))
    (ShorShiftedCompare.finalScope s) (records2 dim D R M cmap off record)
    (ShorShiftedCompare.exits value dim D R M r.cmap off s r.base hv hb' hk').1
    (by simpa only [records2] using
      (ShorShiftedCompare.exits value dim D R M r.cmap off s r.base hv hb' hk').2)

#verify_clean second


noncomputable def third (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 32 140
      ⟨(site2 site), []⟩ (records2 dim D R M cmap off record) off
      (.call "!ctl!condSub" (ShorShiftedSubtract.args value) MapExpr.idM)
      (.call "!ctl!condSub" (ShorShiftedSubtract.args value) MapExpr.idM) :=
  let s := site2 site
  let r := records2 dim D R M cmap off record
  let hb' := site2_fresh "b" site (by decide) hb
  let hk' := site2_fresh "k" site (by decide) hk
  let c := ShorShiftedSubtract.called value dim D R M r.cmap off s r.base hv hb' hk'
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 32) (tf' := 140) c
      (ShorShiftedModularGround.subtraction dim D R M _) (by decide) (by decide))
    (ShorShiftedFlagCondAdd.finalScope s) (records3 dim D R M cmap off record)
    (ShorShiftedSubtract.exits value dim D R M r.cmap off s r.base hv hb' hk').1
    (by simpa only [records3] using
      (ShorShiftedSubtract.exits value dim D R M r.cmap off s r.base hv hb' hk').2)

#verify_clean third


noncomputable def fourth (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 31 140
      ⟨(site3 site), []⟩ (records3 dim D R M cmap off record) off
      (.call "!ctl!ctrlCompare" (ShorShiftedCtrlCompare.args value) MapExpr.idM)
      (.call "!ctl!ctrlCompare" (ShorShiftedCtrlCompare.args value) MapExpr.idM) :=
  let s := site3 site
  let r := records3 dim D R M cmap off record
  let hb' := site3_fresh "b" site (by decide) hb
  let hk' := site3_fresh "k" site (by decide) hk
  let c := ShorShiftedCtrlCompare.called value dim D R M r.cmap off s r.base hv hb' hk'
  CertifiedPacket.withExits
    c
    (ShorShiftedCtrlCompare.finalScope s) (records4 dim D R M cmap off record)
    (ShorShiftedCtrlCompare.exits value dim D R M r.cmap off s r.base hv hb' hk').1
    (by simpa only [records4] using
      (ShorShiftedCtrlCompare.exits value dim D R M r.cmap off s r.base hv hb' hk').2)

#verify_clean fourth


noncomputable def fifth (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 31 143
      ⟨site4 site, []⟩ (records4 dim D R M cmap off record) off
      ShorShiftedFinalCopy.source ShorShiftedFinalCopy.target :=
  let r := records4 dim D R M cmap off record
  CertifiedFuel.increase (sf' := 31) (tf' := 143)
    (ShorShiftedFinalCopy.certificate dim D R M r.cmap off (site4 site) r.base)
    (by qppm_kernel_rfl) (by decide) (by decide)

#verify_clean fifth


noncomputable def work (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) :=
  CertifiedPacket.seqFourRightSuffix
    (first value dim D R M cmap off site record hv hb hk)
    (second modulus dim D R M cmap off site record hn hb hk)
    (third modulus dim D R M cmap off site record hn hb hk)
    (fourth value dim D R M cmap off site record hv hb hk)
    (fifth dim D R M cmap off site record)

#verify_clean work
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
