import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceRun
import FormalRV.QParamSpecPPM.CitedAllocationTransport

/-! Constant preparation loops with caller-supplied values, lengths, entries and record maps. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open ShorLocalCallees (context)

def runSummary (cap : Capacity) (op : Operands) (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs cap.tf
      ⟨site, []⟩ (targetCell op) where
  out := (scopedCell op site).1
  after := ⟨(scopedCell op site).2.1, (scopedCell op site).2.2⟩
  records := mWidth (scopedCell op site).1
  scope := cap.runScope op site
  width := rfl

def skipSummary (cap : Capacity) (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs cap.tf ⟨site, []⟩ .nop :=
  ⟨.nop, ⟨site, []⟩, .lit 0, cap.skipScope site, rfl⟩

def summary (cap : Capacity) (op : Operands) (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 1)
      ⟨site, []⟩ (targetBody op) :=
  CitedScopeSummary.Summary.ite (guard op) (runSummary cap op site)
    (skipSummary cap (runSummary cap op site).after.next)

noncomputable def runAllocation (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (runSummary cap op site).out := by
  have shape : ScopedCheckedRun.target site (cell op) = (runSummary cap op site).out := by
    exact cell_shape op site
  exact (CitedAllocationSummary.run ((context dim D R M).cfgAt off)
    ⟨record, cap.cmap⟩ site (cell op) (backend_check op)).retarget shape

noncomputable def allocation (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (summary cap op site).out :=
  CitedAllocationSummary.Summary.ite (guard op)
    (runAllocation cap op dim D R M off site record)
    ⟨.skip, ⟨(runAllocation cap op dim D R M off site record).after.base, cap.cmap⟩, rfl⟩

def inside (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "b" (.lit 0)) (.lit 3))

def recordInside (cap : Capacity) (op : Operands) (site record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "b") (.lit 0))
    (recordPitch "b" op.bits (summary cap op (inside site)).records))

noncomputable def layout (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) :
    LoopLayout ShorCompileStages.resolvedGs (cap.tf + 1)
      ((context dim D R M).cfgAt off) ⟨site, []⟩ ⟨record, cap.cmap⟩
      "b" (.lit 0) op.bits (targetBody op) :=
  CitedAllocationSummary.loopLayout (summary cap op (.lit 0)) (.lit 3)
    (by qppm_kernel_rfl) hygiene (summary cap op (inside site))
    (by qppm_kernel_rfl)
    (allocation cap op dim D R M off (inside site)
      (recordInside cap op site record))

noncomputable def loop (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) :
    CitedCallDraft.Draft (context dim D R M) (cap.sf + 2) (cap.tf + 2)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      (.forRange "b" (.lit 0) op.bits (sourceBody op))
      (.forRange "b" (.lit 0) op.bits (targetBody op)) :=
  CitedLoopDraft.assembleChecked false (layout cap op dim D R M off site record hygiene)
    (branch cap op dim D R M off (inside site)
      (recordInside cap op site record))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean runSummary
#verify_clean skipSummary
#verify_clean summary
#verify_clean runAllocation
#verify_clean allocation
#verify_clean layout
#verify_clean loop

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance
