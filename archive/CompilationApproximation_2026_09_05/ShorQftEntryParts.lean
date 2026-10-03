import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedActualQft
import FormalRV.QParamSpecPPM.CertifiedNormalizedRun

/-! Small certificates for the actual printed QFT leaves at a caller allocation entry. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryParts
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorPrintedReadout (printedContext printedGs)

def args : List GExpr := [.var "m", .lit 0]

def gadget : PPMGadget :=
  (printedGs.find? (fun g ↦ g.name == "qftInv")).get (by qppm_kernel_rfl)

def targetBody : QParamPPMAST := ScopedCallBoundary.targetBody gadget args (.lit 0)

def hTarget : QParamPPMAST := match targetBody with
  | .app (.forRange _ _ _ (.app _ h)) _ => h
  | _ => .nop

def hSource : Circ := .H (.add (.lit 0) (.var "i"))

def hScoped (s : Scope) : QParamPPMAST × GExpr × AMap :=
  (inlineAt printedGs 125 s.next s.names hTarget).get (by qppm_kernel_rfl)

def hScope (s : Scope) : CitedScopeSummary.Summary printedGs 125 s hTarget where
  out := (hScoped s).1
  after := ⟨(hScoped s).2.1, (hScoped s).2.2⟩
  records := mWidth (hScoped s).1
  scope := by qppm_kernel_rfl
  width := rfl

noncomputable def hadamard (dim D R M : Nat) (s : Scope) (a : Cursor) (off : GExpr) :=
  CertifiedNormalizedRun.certificate (ctx := printedContext dim D R M) (sf := 29)
    (r0 := a) (off := off) (src := hSource) s.next (hScope s)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (by qppm_kernel_rfl)

#verify_clean hScope
#verify_clean hadamard
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryParts
