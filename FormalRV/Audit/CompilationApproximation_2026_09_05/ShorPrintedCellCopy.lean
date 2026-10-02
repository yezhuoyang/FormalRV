import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellSyntax
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopyOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedReadout
import FormalRV.QParamSpecPPM.CertifiedNormalizedRun

/-! Both emitted outer CX copies, normalized exactly as the renderer normalizes them.
Their original raw labels come from the actual compiled cell, not standalone emission. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedCellCopy
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorPrintedReadout (printedContext printedGs)

def target (before : Bool) : QParamPPMAST :=
  DJTransport.railNorm (if before then ShorCell.beforeTarget else ShorCell.afterTarget)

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
  CertifiedNormalizedRun.certificate (ctx := printedContext dim D R M) (sf := 49)
    (r0 := ⟨record, cmap⟩) (off := off) (src := ShorCellControlCopy.source)
    site (scope before site) (by cases before <;> qppm_kernel_rfl)
    (by cases before <;> qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem physical_admission (before : Bool) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv)
    (hj : (GExpr.var "j").eval env [] < (GExpr.var "m").eval env [])
    (hdata : off.eval env [] + (GExpr.var "m").eval env [] +
      4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + 3 ≤ R)
    (hrec : R + record.eval env [] + 9 ≤ M) (hfit : M < dim) :
    (certificate before dim D R M cmap off site record).packet.conditions env :=
  ShorCellControlCopy.physical_admission dim D R M cmap off site record env
    hj hdata hanc hrec hfit

theorem full_bounds (before : Bool) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv) :
    (certificate before dim D R M cmap off site record).packet.bounds env =
      ScopedProductionCore.Bounds.exact := rfl

#verify_clean scope
#verify_clean certificate
#verify_clean physical_admission
#verify_clean full_bounds
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedCellCopy
