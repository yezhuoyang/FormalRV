import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPBeforeCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPAfterCopy
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopyOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadout
import FormalRV.QParamSpecPPM.CertifiedNormalizedRun

/-! Both emitted MCP control copies, normalized exactly as the renderer normalizes them.
Their original raw labels come from the actual compiled gadget, not standalone emission. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPCopy
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorPrintedReadout (printedContext printedGs)

def target (before : Bool) : QParamPPMAST :=
  DJTransport.railNorm (if before then ShorMCPBeforeCopy.target else ShorMCPAfterCopy.target)

def scopedBody (before : Bool) (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt printedGs 1024 site [] (target before)).get
    (by cases before <;> qppm_kernel_rfl)

def scope (before : Bool) (site : GExpr) :
    CitedScopeSummary.Summary printedGs 1024 ⟨site, []⟩ (target before) where
  out := (scopedBody before site).1
  after := ⟨(scopedBody before site).2.1, (scopedBody before site).2.2⟩
  records := mWidth (scopedBody before site).1
  scope := by cases before <;> qppm_kernel_rfl
  width := rfl

noncomputable def certificate (before : Bool) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) :=
  CertifiedNormalizedRun.certificate (ctx := printedContext dim D R M) (sf := 43)
    (r0 := ⟨record, cmap⟩) (off := off) (src := ShorMCPControlCopy.source)
    site (scope before site) (by cases before <;> qppm_kernel_rfl)
    (by cases before <;> qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem physical_admission (before : Bool) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv)
    (hdata : off.eval env [] + 4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + 3 ≤ R)
    (hrec : R + record.eval env [] + 9 ≤ M) (hfit : M < dim) :
    (certificate before dim D R M cmap off site record).packet.conditions env :=
  ShorMCPControlCopy.physical_admission dim D R M cmap off site record env
    hdata hanc hrec hfit

theorem full_bounds (before : Bool) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv) :
    (certificate before dim D R M cmap off site record).packet.bounds env =
      ScopedProductionCore.Bounds.exact := rfl

#verify_clean scope
#verify_clean certificate
#verify_clean physical_admission
#verify_clean full_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedMCPCopy
