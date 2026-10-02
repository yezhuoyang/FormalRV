import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagMaskedScalars
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedAdderScalars
import FormalRV.QParamSpecPPM.CertifiedExplicitExits
import FormalRV.QParamSpecPPM.CertifiedFuel

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
attribute [local irreducible] ShorShiftedFlagMasked.certificate ShorShiftedAdder.called

def args (value : GExpr) : List GExpr :=
  ShorMaskedInstance.args (ShorShiftedFlagMasked.operands value)

theorem masked_ground (value : GExpr) (dim D R M : Nat) :
    FormalRV.QParam.groundAfter (context dim D R M).gs 26
      (.call "!ctl!prepMasked" (args value) MapExpr.idM) = true := by qppm_kernel_rfl

theorem adder_ground (dim D R M : Nat) :
    FormalRV.QParam.groundAfter (context dim D R M).gs 20
      (.call "!ctl!adder" ShorShiftedDescendingClosed.args MapExpr.idM) = true := by
  qppm_kernel_rfl

noncomputable def first (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) :=
  let c := ShorShiftedFlagMasked.certificate value dim D R M cmap off site record hv hb
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 27) (tf' := 137) c
      (masked_ground value dim D R M) (by change 26 ≤ 27; decide)
      (by change 136 ≤ 137; decide))
    (ShorShiftedFlagMasked.exitScope site) (ShorShiftedFlagMasked.exitRecords cmap record)
    (ShorShiftedFlagMasked.exits value dim D R M cmap off site record hv hb).1
    (ShorShiftedFlagMasked.exits value dim D R M cmap off site record hv hb).2

noncomputable def second (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hk : "k" ∉ site.freeVars []) :=
  let s := (ShorShiftedFlagMasked.exitScope site).next
  let r := (ShorShiftedFlagMasked.exitRecords cmap record).base
  let h := ShorShiftedFlagMasked.scope_free "k" site (by decide) hk
  let c := ShorShiftedAdder.called dim D R M cmap off s r h
  CertifiedPacket.withExits
    (CertifiedFuel.increase (sf' := 26) (tf' := 136) c
      (adder_ground dim D R M) (by decide) (by decide))
    (ShorShiftedAdder.finalScope s) (ShorShiftedAdder.finalRecords dim D R M cmap off r)
    (ShorShiftedAdder.exits dim D R M cmap off s r h).1
    (ShorShiftedAdder.exits dim D R M cmap off s r h).2

noncomputable def third (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) :=
  let s := (ShorShiftedFlagMasked.exitScope site).next
  let r := (ShorShiftedFlagMasked.exitRecords cmap record).base
  ShorShiftedFlagMasked.certificate value dim D R M cmap off
    (ShorShiftedAdder.finalScope s).next
    (ShorShiftedAdder.finalRecords dim D R M cmap off r).base hv
    (ShorShiftedAdder.final_scope_free "b" s (by decide)
      (ShorShiftedFlagMasked.scope_free "b" site (by decide) hb))

noncomputable def body (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  CertifiedPacket.seq (first value dim D R M cmap off site record hv hb)
    (CertifiedPacket.seq (second dim D R M cmap off site record hk)
      (third value dim D R M cmap off site record hv hb))

def gadget : GadgetDef :=
  (FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl.find "!ctl!condAdd").get
    (by qppm_kernel_rfl)

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g => g.name == "!ctl!condAdd")).get
    (by qppm_kernel_rfl)

noncomputable def called (value : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 29 139
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!condAdd" (args value) MapExpr.idM)
      (.call "!ctl!condAdd" (args value) MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body value dim D R M cmap off site record hv hb hk)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean masked_ground
#verify_clean adder_ground
#verify_clean first
#verify_clean second
#verify_clean third
#verify_clean body
#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedFlagCondAdd
