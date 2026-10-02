import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedActualQft
import FormalRV.QParamSpecPPM.CertifiedNormalizedRun

/-! The printed inverse-QFT swap call at an arbitrary caller entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntrySwap
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorPrintedReadout (printedContext printedGs)
open FormalRV.Audit.Vanilla.CtrlDescend (shGadgetsCtl)

def args : List GExpr := [.add (.lit 0) (.var "i"),
  .sub (.sub (.add (.lit 0) (.var "m")) (.lit 1)) (.var "i")]

def gadget : GadgetDef := (shGadgetsCtl.find "swapW").get (by qppm_kernel_rfl)

def targetGadget : PPMGadget :=
  (printedGs.find? (fun g ↦ g.name == "swapW")).get (by qppm_kernel_rfl)

def source : Circ := ScopedCallBoundary.sourceBody gadget args

def target : QParamPPMAST := ScopedCallBoundary.targetBody targetGadget args (.lit 0)

def scopedBody (s : Scope) : QParamPPMAST × GExpr × AMap :=
  (inlineAt printedGs 125 s.next s.names target).get (by qppm_kernel_rfl)

def scope (s : Scope) : CitedScopeSummary.Summary printedGs 125 s target where
  out := (scopedBody s).1
  after := ⟨(scopedBody s).2.1, (scopedBody s).2.2⟩
  records := mWidth (scopedBody s).1
  scope := by qppm_kernel_rfl
  width := rfl

noncomputable def body (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr) :=
  CertifiedNormalizedRun.certificate (ctx := printedContext dim D R M) (sf := 29)
    (r0 := a) (off := off) (src := source) s.next (scope s)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (by qppm_kernel_rfl)

noncomputable def called (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr) :
    CertifiedPacket.Certificate (printedContext dim D R M) 30 126 s a off
      (.call "swapW" args MapExpr.idM) (.call "swapW" args MapExpr.idM) :=
  CertifiedPacket.callWithEntryBodies (g := gadget) (pg := targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (body dim D R M ⟨s.next, []⟩ a off) rfl rfl rfl (by qppm_kernel_rfl)

#verify_clean scope
#verify_clean body
#verify_clean called
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntrySwap
