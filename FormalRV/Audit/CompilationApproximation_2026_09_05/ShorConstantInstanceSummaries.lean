import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceCall

/-! Unconditional layout evidence for a retained constant-preparation call. These summaries
accept arbitrary entry expressions and require no physical-admission hypothesis. The outer
multiplication loop can therefore count the callee even when it has zero runtime trips. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)

def loopSummary (cap : Capacity) (op : Operands) (site : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 2)
      ⟨site, []⟩ (targetLoop op) :=
  CitedScopeSummary.Summary.forRange (summary cap op (.lit 0)) (.lit 3)
    (by qppm_kernel_rfl) hygiene (summary cap op (inside site))

noncomputable def loopAllocation (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (loopSummary cap op site hygiene).out :=
  CitedAllocationSummary.Summary.forRange (summary cap op (inside site)).width
    (by qppm_kernel_rfl)
    (allocation cap op dim D R M off (inside site) (recordInside cap op site record))

def calledSummary (cap : Capacity) (op : Operands) (site : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true)
    (h : Hygiene op) (hs : "b" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 3)
      ⟨site, []⟩ (.call "!ctl!prepConst" (args op) MapExpr.idM) where
  out := (loopSummary cap op site hygiene).out
  after := ⟨(loopSummary cap op site hygiene).after.next, []⟩
  records := (loopSummary cap op site hygiene).records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ _ _
    (ShorControlledPrep.target_lookup .constant) (by qppm_kernel_rfl) (by
      rw [← target_pin op site h hs]
      exact (loopSummary cap op site hygiene).scope)
  width := (loopSummary cap op site hygiene).width

noncomputable def calledAllocation (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true)
    (h : Hygiene op) (hs : "b" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (calledSummary cap op site hygiene h hs).out :=
  loopAllocation cap op dim D R M off site record hygiene

theorem calledAllocation_map (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true)
    (h : Hygiene op) (hs : "b" ∉ site.freeVars []) :
    (calledAllocation cap op dim D R M off site record hygiene h hs).after.cmap =
      cap.cmap := rfl

#verify_clean loopSummary
#verify_clean loopAllocation
#verify_clean calledSummary
#verify_clean calledAllocation
#verify_clean calledAllocation_map

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance
