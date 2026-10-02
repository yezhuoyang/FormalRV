import FormalRV.QParamSpecPPM.CertifiedPacketRun
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntryContracts
import FormalRV.QParamSpecPPM.CitedRunSiteHygiene

/-! The comparison's exposed CCX at arbitrary caller expressions. Its allocation summary
keeps every generated record binding; later calls receive that exact map. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCopyEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ScopedProductionCore
open ShorLocalCallees (context)

def scopedCopy (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt ShorCompileStages.resolvedGs 131 site [] ShorMultiplicationCtrlCompare.copyTarget).get
    (by qppm_kernel_rfl)

theorem target_shape (site : GExpr) :
    ScopedCheckedRun.target site ShorMultiplicationCtrlCompare.copySource =
      (scopedCopy site).1 := by
  qppm_kernel_rfl

def scope (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 131
      ⟨site, []⟩ ShorMultiplicationCtrlCompare.copyTarget where
  out := (scopedCopy site).1
  after := ⟨(scopedCopy site).2.1, (scopedCopy site).2.2⟩
  records := mWidth (scopedCopy site).1
  scope := by qppm_kernel_rfl
  width := rfl

noncomputable def certificate (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :
    CertifiedPacket.Certificate (context dim D R M) 21 131
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationCtrlCompare.copySource ShorMultiplicationCtrlCompare.copyTarget :=
  CertifiedPacket.run site (scope site) (by qppm_kernel_rfl) (target_shape site)
    (by qppm_kernel_rfl)

noncomputable def draft (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :
    CitedPacketDraft.Draft (context dim D R M) 21 131
      ⟨site, []⟩ ⟨record, cmap⟩ off
      ShorMultiplicationCtrlCompare.copySource ShorMultiplicationCtrlCompare.copyTarget :=
  (certificate dim D R M cmap off site record).packet

noncomputable def allocation (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cmap⟩ (scope site).out :=
  (certificate dim D R M cmap off site record).allocationSummary

theorem exits_match (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :
    (scope site).after = (draft dim D R M cmap off site record).after ∧
    (allocation dim D R M cmap off site record).after =
      (draft dim D R M cmap off site record).records :=
  ⟨CertifiedPacket.scope_exit (certificate dim D R M cmap off site record),
    CertifiedPacket.record_exit (certificate dim D R M cmap off site record)⟩

theorem bounds_exact (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) (env : VarEnv) :
    (draft dim D R M cmap off site record).bounds env = Bounds.exact := rfl

theorem site_shape (site : GExpr) :
    (scope site).after.next = ScopedRunAllocation.finalBase site
      (ScopedCheckedRun.merged ShorMultiplicationCtrlCompare.copySource) := by
  qppm_kernel_rfl

theorem site_freeVars (site : GExpr) :
    (scope site).after.next.freeVars [] = site.freeVars [] := by
  rw [site_shape, ScopedRunAllocation.finalBase_freeVars]

theorem record_map_length (dim D R M : Nat) (cmap : CMap) (off site record : GExpr) :
    (allocation dim D R M cmap off site record).after.cmap.length = cmap.length + 42 := by
  qppm_kernel_rfl

#verify_clean target_shape
#verify_clean scope
#verify_clean certificate
#verify_clean draft
#verify_clean allocation
#verify_clean exits_match
#verify_clean bounds_exact
#verify_clean site_shape
#verify_clean site_freeVars
#verify_clean record_map_length

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCopyEntry
