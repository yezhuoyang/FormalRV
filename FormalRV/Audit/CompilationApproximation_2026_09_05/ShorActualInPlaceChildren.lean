import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceArguments
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualMultiplierOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedInPlaceChildren

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorShiftedInPlace (site1 site2 records1 records2 finalScope finalRecords
  site2_fresh multiplication_ground)
attribute [local irreducible] ShorActualMultiplier.called ShorShiftedSwapCall.called
attribute [local irreducible] records1 records2

noncomputable def first (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 40 149
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!modMulConst" (ShorActualMultiplier.args a.a) MapExpr.idM)
      (.call "!ctl!modMulConst" (ShorActualMultiplier.args a.a) MapExpr.idM) :=
  let c := ShorActualMultiplier.called a.a dim D R M cmap off site record
    a.a_b_free a.a_w_free hb hk hw
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 40) (tf' := 149) c
      (multiplication_ground dim D R M _) (by decide) (by decide))
    ⟨site1 site, []⟩ (records1 dim D R M cmap record)
    (ShorActualMultiplier.exits a.a dim D R M cmap off site record
      a.a_b_free a.a_w_free hb hk hw).1
    (by simpa only [records1] using
      (ShorActualMultiplier.exits a.a dim D R M cmap off site record
        a.a_b_free a.a_w_free hb hk hw).2)

noncomputable def third (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 39 148
      ⟨site2 site, []⟩ (records2 dim D R M cmap record) off
      (.call "!ctl!modMulConst" (ShorActualMultiplier.args a.inverse) MapExpr.idM)
      (.call "!ctl!modMulConst" (ShorActualMultiplier.args a.inverse) MapExpr.idM) :=
  let r := records2 dim D R M cmap record
  let hb' := site2_fresh "b" site (by decide) hb
  let hk' := site2_fresh "k" site (by decide) hk
  let hw' := site2_fresh "w" site (by decide) hw
  let c := ShorActualMultiplier.called a.inverse dim D R M r.cmap off
    (site2 site) r.base a.inverse_b_free a.inverse_w_free hb' hk' hw'
  CertifiedPacket.withExits c (finalScope site) (finalRecords dim D R M cmap record)
    (ShorActualMultiplier.exits a.inverse dim D R M r.cmap off (site2 site) r.base
      a.inverse_b_free a.inverse_w_free hb' hk' hw').1
    (by simpa only [finalRecords] using
      (ShorActualMultiplier.exits a.inverse dim D R M r.cmap off (site2 site) r.base
        a.inverse_b_free a.inverse_w_free hb' hk' hw').2)

noncomputable def body (a : Actuals) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) :=
  CertifiedPacket.seq (first a dim D R M cmap off site record hb hk hw)
    (CertifiedPacket.seq (ShorShiftedInPlace.second dim D R M cmap off site record hs)
      (third a dim D R M cmap off site record hb hk hw))

#verify_clean first
#verify_clean third
#verify_clean body
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlace
