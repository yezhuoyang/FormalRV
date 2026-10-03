import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPBeforeCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPAfterCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEntries
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPEncodeCallOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorActualInPlaceOutputs
import FormalRV.QParamSpecPPM.CertifiedCallEmbed
import FormalRV.QParamSpecPPM.CertifiedLeftRightGrouping

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] ShorMCPEncodeCall.called ShorMCPControlCopy.certificate
attribute [local irreducible] ShorMCPBeforeCopy.certificate ShorMCPAfterCopy.certificate
attribute [local irreducible] ShorActualInPlace.called records1 records2 records3 records4

noncomputable def first (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hr : "r" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 46 154
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!encodeAdapter" ShorMCPEncodeCall.args MapExpr.idM)
      (.call "!ctl!encodeAdapter" ShorMCPEncodeCall.args MapExpr.idM) :=
  let c := ShorMCPEncodeCall.called dim D R M cmap off site record hr
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 46) (tf' := 154) c
      (encode_ground dim D R M _) (by decide) (by decide))
    ⟨site1 site, []⟩ (records1 cmap record)
    (ShorMCPEncodeCall.exits dim D R M cmap off site record hr).1
    (by simpa only [records1] using
      (ShorMCPEncodeCall.exits dim D R M cmap off site record hr).2)

noncomputable def beforeCopy (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 43 152
      ⟨site1 site, []⟩ (records1 cmap record) off
      ShorMCPControlCopy.source ShorMCPBeforeCopy.target :=
  let r := records1 cmap record
  let c := ShorMCPBeforeCopy.certificate dim D R M r.cmap off (site1 site) r.base
  CertifiedPacket.withExits c ⟨site2 site, []⟩ (records2 dim D R M cmap off record)
    (ShorMCPBeforeCopy.exits dim D R M r.cmap off (site1 site) r.base).1
    (by simpa only [records2] using
      (ShorMCPBeforeCopy.exits dim D R M r.cmap off (site1 site) r.base).2)

noncomputable def inPlace (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 43 152
      ⟨site2 site, []⟩ (records2 dim D R M cmap off record) off
      (.embed (.var "bits") (.call "!ctl!modMulInPlace" (ShorActualInPlace.args a) MapExpr.idM))
      (.embed (.var "bits") (.call "!ctl!modMulInPlace" (ShorActualInPlace.args a) MapExpr.idM)) :=
  let r := records2 dim D R M cmap off record
  let hb' := site2_fresh "b" site (by decide) hb
  let hk' := site2_fresh "k" site (by decide) hk
  let hw' := site2_fresh "w" site (by decide) hw
  let hs' := site2_fresh "s" site (by decide) hs
  let c := ShorActualInPlace.called a dim D R M r.cmap (.add off (.var "bits"))
    (site2 site) r.base hb' hk' hw' hs'
  let h := ShorActualInPlace.exits a dim D R M r.cmap (.add off (.var "bits"))
    (site2 site) r.base hb' hk' hw' hs'
  CertifiedPacket.withExits (CertifiedPacket.embedCall (.var "bits") c)
    ⟨site3 site, []⟩ (records3 dim D R M cmap off record)
    h.1 (by simpa only [records3] using h.2)

noncomputable def afterCopy (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 44 152
      ⟨site3 site, []⟩ (records3 dim D R M cmap off record) off
      ShorMCPControlCopy.source ShorMCPAfterCopy.target :=
  let r := records3 dim D R M cmap off record
  let c := ShorMCPAfterCopy.certificate dim D R M r.cmap off (site3 site) r.base
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 44) (tf' := 152) c
      (by qppm_kernel_rfl) (by decide) (by decide))
    ⟨site4 site, []⟩ (records4 dim D R M cmap off record)
    (ShorMCPAfterCopy.exits dim D R M r.cmap off (site3 site) r.base).1
    (by simpa only [records4] using
      (ShorMCPAfterCopy.exits dim D R M r.cmap off (site3 site) r.base).2)

noncomputable def last (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hr : "r" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 45 152
      ⟨site4 site, []⟩ (records4 dim D R M cmap off record) off
      (.call "!ctl!encodeAdapter" ShorMCPEncodeCall.args MapExpr.idM)
      (.call "!ctl!encodeAdapter" ShorMCPEncodeCall.args MapExpr.idM) :=
  let r := records4 dim D R M cmap off record
  let hr' := site4_fresh "r" site (by decide) hr
  let c := ShorMCPEncodeCall.called dim D R M r.cmap off (site4 site) r.base hr'
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 45) (tf' := 152) c
      (encode_ground dim D R M _) (by decide) (by decide))
    (finalScope site) (finalRecords dim D R M cmap off record)
    (ShorMCPEncodeCall.exits dim D R M r.cmap off (site4 site) r.base hr').1
    (by simpa only [finalRecords] using
      (ShorMCPEncodeCall.exits dim D R M r.cmap off (site4 site) r.base hr').2)

noncomputable def body (a : ShorActualInPlace.Actuals) (dim D R M : Nat)
    (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) :=
  CertifiedPacket.seq (first dim D R M cmap off site record hr)
    (CertifiedPacket.seqLeftRight
      (CertifiedPacket.seq (beforeCopy dim D R M cmap off site record)
        (inPlace a dim D R M cmap off site record hb hk hw hs))
      (afterCopy dim D R M cmap off site record)
      (last dim D R M cmap off site record hr))

#verify_clean first
#verify_clean beforeCopy
#verify_clean inPlace
#verify_clean afterCopy
#verify_clean last
#verify_clean body
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCP
