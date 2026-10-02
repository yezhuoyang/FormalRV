import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularChildren

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def empty (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 35 144
      ⟨site, []⟩ ⟨record, cmap⟩ off .skip .nop where
  packet := CitedPacketDraft.ofDraft
    (CitedCallDraft.skip (context dim D R M) 34 143 ⟨site, []⟩ ⟨record, cmap⟩ off)
  out := .nop
  circ := .skip
  width := .lit 0
  scope_eq := by qppm_kernel_rfl
  allocated := by qppm_kernel_rfl
  width_eq := rfl

noncomputable def body (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) :=
  CertifiedPacket.ite (.isZero value) (empty dim D R M cmap off site record)
    (work value modulus dim D R M cmap off site record hv hn hb hk)

def args (value modulus : GExpr) : List GExpr :=
  [.var "bits", .lit 2, modulus, value, ShorShiftedFinalCopy.mask, .lit 1,
    ShorShiftedCarry.localControl, ShorShiftedCarry.localScratch]

def gadget : GadgetDef :=
  (FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl.find "!ctl!cAddModN").get
    (by qppm_kernel_rfl)

def targetGadget : PPMGadget :=
  (ShorCompileStages.resolvedGs.find? (fun g => g.name == "!ctl!cAddModN")).get
    (by qppm_kernel_rfl)

noncomputable def called (value modulus : GExpr) (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (hv : "b" ∉ value.freeVars [])
    (hn : "b" ∉ modulus.freeVars []) (hb : "b" ∉ site.freeVars [])
    (hk : "k" ∉ site.freeVars []) :
    CertifiedPacket.Certificate (context dim D R M) 37 146
      ⟨site, []⟩ ⟨record, cmap⟩ off
      (.call "!ctl!cAddModN" (args value modulus) MapExpr.idM)
      (.call "!ctl!cAddModN" (args value modulus) MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body value modulus dim D R M cmap off site record hv hn hb hk)
    rfl rfl (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean empty
#verify_clean body
#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedModularComposition
