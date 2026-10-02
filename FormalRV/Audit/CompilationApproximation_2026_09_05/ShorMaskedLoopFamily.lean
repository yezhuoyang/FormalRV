import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedRunFamily

/-! Masked preparation loops with caller-supplied values, lengths, entries and record maps. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedFamily

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open ShorLocalCallees (context)

def runSummary (cap : Capacity) (role : Role) (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs cap.tf
      ⟨site, []⟩ (targetCell role) where
  out := (scopedCell role site).1
  after := ⟨(scopedCell role site).2.1, (scopedCell role site).2.2⟩
  records := mWidth (scopedCell role site).1
  scope := cap.runScope role site
  width := rfl

def skipSummary (cap : Capacity) (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs cap.tf ⟨site, []⟩ .nop :=
  ⟨.nop, ⟨site, []⟩, .lit 0, cap.skipScope site, rfl⟩

def summary (cap : Capacity) (role : Role) (value site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 1)
      ⟨site, []⟩ (targetBody role value) :=
  CitedScopeSummary.Summary.ite (guard value) (runSummary cap role site)
    (skipSummary cap (runSummary cap role site).after.next)

noncomputable def runAllocation (cap : Capacity) (role : Role) (dim D R M : Nat)
    (site record : GExpr) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt (.lit 0))
      ⟨record, cap.cmap⟩ (runSummary cap role site).out := by
  have shape : ScopedCheckedRun.target site (cell role) = (runSummary cap role site).out := by
    cases role <;> qppm_kernel_rfl
  exact shape ▸ CitedAllocationSummary.run ((context dim D R M).cfgAt (.lit 0))
    ⟨record, cap.cmap⟩ site (cell role) (by cases role <;> qppm_kernel_rfl)

noncomputable def allocation (cap : Capacity) (role : Role) (dim D R M : Nat)
    (value site record : GExpr) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt (.lit 0))
      ⟨record, cap.cmap⟩ (summary cap role value site).out :=
  CitedAllocationSummary.Summary.ite (guard value)
    (runAllocation cap role dim D R M site record)
    ⟨.skip, ⟨(runAllocation cap role dim D R M site record).after.base, cap.cmap⟩, rfl⟩

def inside (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "b" (.lit 0)) (.lit 21))

def recordInside (cap : Capacity) (role : Role) (length value site record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "b") (.lit 0))
    (recordPitch "b" length (summary cap role value (inside site)).records))

noncomputable def layout (cap : Capacity) (role : Role) (dim D R M : Nat)
    (length value site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true) :
    LoopLayout ShorCompileStages.resolvedGs (cap.tf + 1)
      ((context dim D R M).cfgAt (.lit 0)) ⟨site, []⟩ ⟨record, cap.cmap⟩
      "b" (.lit 0) length (targetBody role value) :=
  CitedAllocationSummary.loopLayout (summary cap role value (.lit 0)) (.lit 21)
    (by cases role <;> qppm_kernel_rfl) hygiene (summary cap role value (inside site))
    (by cases role <;> qppm_kernel_rfl)
    (allocation cap role dim D R M value (inside site)
      (recordInside cap role length value site record))

noncomputable def loop (cap : Capacity) (role : Role) (dim D R M : Nat)
    (length value site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true) :
    CitedCallDraft.Draft (context dim D R M) (cap.sf + 2) (cap.tf + 2)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0)
      (.forRange "b" (.lit 0) length (sourceBody role value))
      (.forRange "b" (.lit 0) length (targetBody role value)) :=
  CitedLoopDraft.assembleChecked false (layout cap role dim D R M length value site record hygiene)
    (branch cap role dim D R M value (inside site)
      (recordInside cap role length value site record))
    (by cases role <;> qppm_kernel_rfl) (by cases role <;> qppm_kernel_rfl)

#verify_clean runSummary
#verify_clean skipSummary
#verify_clean summary
#verify_clean runAllocation
#verify_clean allocation
#verify_clean layout
#verify_clean loop

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedFamily
