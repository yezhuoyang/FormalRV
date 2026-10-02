import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopyOutputs
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPControlCopyWidth
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSyntax

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPBeforeCopy
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def rawTarget : QParamPPMAST :=
  (match ShorMultiplication.targetMCP.body with
    | .app _ (.app (.app copy _) _) => some copy
    | _ => none).get (by qppm_kernel_rfl)

def target : QParamPPMAST := rawTarget.substEWithAvoid []
  [("__cw", ShorMCPEncodeLeaf.control), ("__anc", ShorMCPEncodeLeaf.scratch)]

def scopedCopy (site : GExpr) :=
  (ScopedCalls.inlineAt ShorCompileStages.resolvedGs 152 site [] target).get
    (by qppm_kernel_rfl)

def scope (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 152 ⟨site, []⟩ target where
  out := (scopedCopy site).1
  after := ⟨(scopedCopy site).2.1, (scopedCopy site).2.2⟩
  records := ToCirc.mWidth (scopedCopy site).1
  scope := by qppm_kernel_rfl
  width := rfl

noncomputable def certificate (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) :=
  CertifiedPacket.run (ctx := context dim D R M) (sf := 43)
    (r0 := ⟨record, cmap⟩) (off := off) (src := ShorMCPControlCopy.source) site (scope site)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)


theorem exits (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (certificate dim D R M cmap off site record).packet.after =
        ShorMCPControlCopy.exitScope site ∧
      (certificate dim D R M cmap off site record).packet.records =
        ShorMCPControlCopy.exitRecords dim D R M cmap off record := by
  constructor <;> qppm_kernel_rfl

theorem physical_admission (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv)
    (hdata : off.eval env [] + 4 * (GExpr.var "bits").eval env [] + 7 ≤ D)
    (hanc : D + site.eval env [] + 3 ≤ R)
    (hrec : R + record.eval env [] + 9 ≤ M) (hfit : M < dim) :
    (certificate dim D R M cmap off site record).packet.conditions env :=
  ShorMCPControlCopy.physical_admission dim D R M cmap off site record env
    hdata hanc hrec hfit

theorem intervals (dim D R M : Nat) (cmap : ToCirc.CMap)
    (off site record : GExpr) (env : VarEnv) :
    (certificate dim D R M cmap off site record).packet.lo env = R + record.eval env [] ∧
      (certificate dim D R M cmap off site record).packet.hi env =
        R + record.eval env [] + 9 :=
  ShorMCPControlCopy.intervals dim D R M cmap off site record env

theorem width_formula (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (certificate dim D R M cmap off site record).width =
      (ShorMCPControlCopy.scope (.lit 0)).records := by qppm_kernel_rfl

theorem isExact (dim D R M : Nat) (cmap : ToCirc.CMap) (off site record : GExpr) :
    (certificate dim D R M cmap off site record).packet.isExact = true := by qppm_kernel_rfl

#verify_clean exits
#verify_clean physical_admission
#verify_clean intervals
#verify_clean width_formula
#verify_clean isExact

#verify_clean scope
#verify_clean certificate
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMCPBeforeCopy
