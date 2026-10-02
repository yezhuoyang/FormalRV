import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompareEntries
import FormalRV.QParamSpecPPM.CertifiedExplicitExits
import FormalRV.QParamSpecPPM.CertifiedFuel
import FormalRV.QParamSpecPPM.CertifiedPacketGrouping

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def complement (value : GExpr) : GExpr := .sub (.pow (.lit 2) (.var "bits")) value

theorem complement_fresh (value : GExpr) (hv : "b" ∉ value.freeVars []) :
    "b" ∉ (complement value).freeVars [] := by
  simp [complement, FormalRV.Symbolic.NExpr.freeVars, hv]

noncomputable def first (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) :=
  let c := ShorShiftedMasked.certificate (complement value) dim D R M cmap off site record
      (complement_fresh value hv) hb
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 29) (tf' := 138) c
      (by qppm_kernel_rfl) (by change 26 ≤ 29; decide) (by change 136 ≤ 138; decide))
    (ShorShiftedMasked.exitScope site) (records1 cmap record)
    (ShorShiftedMasked.exits (complement value) dim D R M cmap off site record
      (complement_fresh value hv) hb).1
    (ShorShiftedMasked.exits (complement value) dim D R M cmap off site record
      (complement_fresh value hv) hb).2

noncomputable def second (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hk : "k" ∉ site.freeVars []) :=
  let s := site1 site
  let r := records1 cmap record
  let h := site1_fresh "k" site (by decide) hk
  let c := ShorShiftedMajorityClosed.called dim D R M cmap off s r.base h
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 28) (tf' := 137) c
      (by qppm_kernel_rfl) (by decide) (by decide))
    (ShorShiftedForwardCarry.exitScope s) (records2 dim D R M cmap off record)
    (ShorShiftedForwardCarry.majority_exits dim D R M cmap off s r.base h).1
    (ShorShiftedForwardCarry.majority_exits dim D R M cmap off s r.base h).2

noncomputable def third (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :=
  let s := site2 site
  let r := records2 dim D R M cmap off record
  let c := ShorShiftedCompareCopy.certificate dim D R M cmap off s r.base
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 27) (tf' := 135) c
      (by qppm_kernel_rfl) (by decide) (by decide))
    (ShorShiftedCompareCopy.exitScope s) (records3 dim D R M cmap off record)
    (ShorShiftedCompareCopy.exits dim D R M cmap off s r.base).1
    (ShorShiftedCompareCopy.exits dim D R M cmap off s r.base).2

noncomputable def fourth (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hk : "k" ∉ site.freeVars []) :=
  let s := site3 site
  let r := records3 dim D R M cmap off record
  let h := site3_fresh "k" site (by decide) hk
  let c := ShorShiftedDescendingClosed.called .inverse dim D R M r.cmap off s r.base h
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 26) (tf' := 135) c
      (by qppm_kernel_rfl) (by decide) (by decide))
    (ShorShiftedCarry.exitScope s) (records4 dim D R M cmap off record)
    (ShorShiftedCarry.descending_exits .inverse dim D R M r.cmap off s r.base h).1
    (ShorShiftedCarry.descending_exits .inverse dim D R M r.cmap off s r.base h).2

noncomputable def fifth (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) :=
  let r := records4 dim D R M cmap off record
  ShorShiftedMasked.certificate (complement value) dim D R M r.cmap off (site4 site) r.base
      (complement_fresh value hv)
    (site4_fresh "b" site (by decide) hb)

noncomputable def body (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  CertifiedPacket.seq (first value dim D R M cmap off site record hv hb)
    (CertifiedPacket.seq (second dim D R M cmap off site record hk)
      (CertifiedPacket.seqRightLeft (third dim D R M cmap off site record)
        (fourth dim D R M cmap off site record hk)
        (fifth value dim D R M cmap off site record hv hb)))

def args (value : GExpr) : List GExpr :=
  [.var "bits", .lit 2, value, (ShorShiftedMasked.operands value).mask, .lit 1,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

def gadget : GadgetDef :=
  (FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl.find "!ctl!ctrlCompare").get
    (by qppm_kernel_rfl)

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g => g.name == "!ctl!ctrlCompare")).get
    (by qppm_kernel_rfl)

noncomputable def called (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 31 140
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!ctrlCompare" (args value) MapExpr.idM)
      (.call "!ctl!ctrlCompare" (args value) MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body value dim D R M cmap off site record hv hb hk)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean first
#verify_clean second
#verify_clean third
#verify_clean fourth
#verify_clean fifth
#verify_clean body
#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCtrlCompare
