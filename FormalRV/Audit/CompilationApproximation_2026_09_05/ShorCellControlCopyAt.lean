import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopyOutputs

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopyAt
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorCellControlCopy (source)

def target (rawBase : GExpr) : QParamPPMAST :=
  (rotsToPPMFrom rawBase (ScopedCheckedRun.merged source)).1

def scope (site rawBase : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 157
      ⟨site, []⟩ (target rawBase) where
  out := ScopedCheckedRun.target site source
  after := ⟨ScopedRunAllocation.finalBase site (ScopedCheckedRun.merged source),
    ScopedRunAllocation.finalMap [] (ScopedCheckedRun.merged source)⟩
  records := ToCirc.mWidth (ScopedCheckedRun.target site source)
  scope := ScopedRunAllocation.inline_emitted _ 157 site rawBase [] _
    (ScopedCheckedRunIntervals.backend_checked source (by qppm_kernel_rfl))
    (by
      have h : (ScopedCheckedRun.merged source).all
          (fun r ↦ r.axis.all (fun f ↦ decide (f.reg = .q))) = true := by qppm_kernel_rfl
      simpa only [List.all_eq_true, decide_eq_true_eq] using h)
    (by decide)
  width := rfl

noncomputable def certificate (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record rawBase : GExpr) :=
  CertifiedPacket.run (ctx := context dim D R M) (sf := 49)
    (r0 := ⟨record, cmap⟩) (off := off) (src := source) site (scope site rawBase)
    (by qppm_kernel_rfl) rfl (by qppm_kernel_rfl)

theorem exits (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record rawBase : GExpr) :
    (certificate dim D R M cmap off site record rawBase).packet.after =
        ShorCellControlCopy.exitScope site ∧
      (certificate dim D R M cmap off site record rawBase).packet.records =
        ShorCellControlCopy.exitRecords dim D R M cmap off record := by
  constructor <;> qppm_kernel_rfl

theorem conditions (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record rawBase : GExpr) :
    (certificate dim D R M cmap off site record rawBase).packet.conditions =
      (ShorCellControlCopy.certificate dim D R M cmap off site record).packet.conditions := rfl

theorem width_formula (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record rawBase : GExpr) :
    (certificate dim D R M cmap off site record rawBase).width =
      (ShorCellControlCopy.scope (.lit 0)).records := by qppm_kernel_rfl

#verify_clean scope
#verify_clean certificate
#verify_clean exits
#verify_clean conditions
#verify_clean width_formula
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCellControlCopyAt
