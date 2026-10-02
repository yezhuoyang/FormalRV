import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellEntries
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] ShorCellControlCopyAt.certificate ShorMCP.called
attribute [local irreducible] records1 records2

noncomputable def first (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 49 157
      ⟨site, []⟩ ⟨record, cmap⟩ off ShorCellControlCopy.source beforeTarget :=
  let c := ShorCellControlCopyAt.certificate dim D R M cmap off site record beforeBase
  CertifiedPacket.withExits (CertifiedPacket.retarget c before_pin.symm)
    ⟨site1 site, []⟩ (records1 dim D R M cmap off record)
    (ShorCellControlCopyAt.exits dim D R M cmap off site record beforeBase).1
    (by simpa only [records1] using
      (ShorCellControlCopyAt.exits dim D R M cmap off site record beforeBase).2)

noncomputable def middle (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars [])
    (hw : "w" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars [])
    (hr : "r" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 49 157
      ⟨site1 site, []⟩ (records1 dim D R M cmap off record) off
      (.embed (.var "m") (.call "!ctl!modMulMCP" args MapExpr.idM))
      (.embed (.var "m") (.call "!ctl!modMulMCP" args MapExpr.idM)) :=
  let r := records1 dim D R M cmap off record
  let hb' := site1_fresh "b" site hb
  let hk' := site1_fresh "k" site hk
  let hw' := site1_fresh "w" site hw
  let hs' := site1_fresh "s" site hs
  let hr' := site1_fresh "r" site hr
  let c := ShorMCP.called ShorActualInPlace.tripActuals dim D R M r.cmap
    (.add off (.var "m")) (site1 site) r.base hb' hk' hw' hs' hr'
  let h := ShorMCP.exits ShorActualInPlace.tripActuals dim D R M r.cmap
    (.add off (.var "m")) (site1 site) r.base hb' hk' hw' hs' hr'
  CertifiedPacket.withExits (CertifiedPacket.embedCall (.var "m") c)
    ⟨site2 site, []⟩ (records2 dim D R M cmap off record)
    h.1 (by simpa only [records2] using h.2)

noncomputable def last (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 50 158
      ⟨site2 site, []⟩ (records2 dim D R M cmap off record) off
      ShorCellControlCopy.source afterTarget :=
  let r := records2 dim D R M cmap off record
  let c := ShorCellControlCopyAt.certificate dim D R M r.cmap off (site2 site) r.base afterBase
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 50) (tf' := 158)
      (CertifiedPacket.retarget c after_pin.symm)
      (by qppm_kernel_rfl) (by decide) (by decide))
    (finalScope site) (finalRecords dim D R M cmap off record)
    (ShorCellControlCopyAt.exits dim D R M r.cmap off (site2 site) r.base afterBase).1
    (by simpa only [finalRecords] using
      (ShorCellControlCopyAt.exits dim D R M r.cmap off (site2 site) r.base afterBase).2)

noncomputable def certificate (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) (hw : "w" ∉ site.freeVars [])
    (hs : "s" ∉ site.freeVars []) (hr : "r" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 51 159
      ⟨site, []⟩ ⟨record, cmap⟩ off ShorStatements.modCell target :=
  CertifiedPacket.retarget
    (CertifiedPacket.seq
      (CertifiedPacket.seq (first dim D R M cmap off site record)
        (middle dim D R M cmap off site record hb hk hw hs hr))
      (last dim D R M cmap off site record)) target_pin.symm

#verify_clean first
#verify_clean middle
#verify_clean last
#verify_clean certificate
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCell
