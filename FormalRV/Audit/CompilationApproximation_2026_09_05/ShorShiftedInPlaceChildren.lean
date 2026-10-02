import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceEntries
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedSwapCallOutputs
import FormalRV.QParamSpecPPM.CertifiedExplicitExits
import FormalRV.QParamSpecPPM.CertifiedFuel

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] ShorShiftedMultiplierCall.called ShorShiftedSwapCall.called
attribute [local irreducible] records1 records2

noncomputable def first (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 40 149
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!modMulConst" (ShorShiftedMultiplierSyntax.args false) MapExpr.idM)
      (.call "!ctl!modMulConst" (ShorShiftedMultiplierSyntax.args false) MapExpr.idM) :=
  let c := ShorShiftedMultiplierCall.called false dim D R M cmap off site record hb hk hw
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 40) (tf' := 149) c
      (multiplication_ground dim D R M _) (by decide) (by decide))
    ⟨site1 site, []⟩ (records1 dim D R M cmap record)
    (ShorShiftedMultiplierCall.exits false dim D R M cmap off site record hb hk hw).1
    (by simpa only [records1] using
      (ShorShiftedMultiplierCall.exits false dim D R M cmap off site record hb hk hw).2)

noncomputable def second (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hs : "s" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 39 148
      ⟨site1 site, []⟩ (records1 dim D R M cmap record) off
      (.call "!ctl!swapAccMult" ShorShiftedSwapCall.args MapExpr.idM)
      (.call "!ctl!swapAccMult" ShorShiftedSwapCall.args MapExpr.idM) :=
  let r := records1 dim D R M cmap record
  let hs' := site1_fresh "s" site (by decide) hs
  let c := ShorShiftedSwapCall.called dim D R M r.cmap off (site1 site) r.base hs'
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 39) (tf' := 148) c
      (swap_ground dim D R M _) (by decide) (by decide))
    ⟨site2 site, []⟩ (records2 dim D R M cmap record)
    (ShorShiftedSwapCall.exits dim D R M r.cmap off (site1 site) r.base hs').1
    (by simpa only [records2] using
      (ShorShiftedSwapCall.exits dim D R M r.cmap off (site1 site) r.base hs').2)

noncomputable def third (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 39 148
      ⟨site2 site, []⟩ (records2 dim D R M cmap record) off
      (.call "!ctl!modMulConst" (ShorShiftedMultiplierSyntax.args true) MapExpr.idM)
      (.call "!ctl!modMulConst" (ShorShiftedMultiplierSyntax.args true) MapExpr.idM) :=
  let r := records2 dim D R M cmap record
  let hb' := site2_fresh "b" site (by decide) hb
  let hk' := site2_fresh "k" site (by decide) hk
  let hw' := site2_fresh "w" site (by decide) hw
  let c := ShorShiftedMultiplierCall.called true dim D R M r.cmap off
    (site2 site) r.base hb' hk' hw'
  CertifiedPacket.withExits c (finalScope site) (finalRecords dim D R M cmap record)
    (ShorShiftedMultiplierCall.exits true dim D R M r.cmap off
      (site2 site) r.base hb' hk' hw').1
    (by simpa only [finalRecords] using
      (ShorShiftedMultiplierCall.exits true dim D R M r.cmap off
        (site2 site) r.base hb' hk' hw').2)

noncomputable def body (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) :=
  CertifiedPacket.seq (first dim D R M cmap off site record hb hk hw)
    (CertifiedPacket.seq (second dim D R M cmap off site record hs)
      (third dim D R M cmap off site record hb hk hw))

#verify_clean first
#verify_clean second
#verify_clean third
#verify_clean body
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlace
