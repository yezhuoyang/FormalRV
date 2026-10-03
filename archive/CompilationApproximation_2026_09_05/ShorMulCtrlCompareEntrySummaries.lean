import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareEntry

/-! Independent comparison layouts. The allocation chain threads the exposed copy's record
bindings through inverse carry and final preparation without discarding or renaming them. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)

def firstScope (cmap : CMap) (site : GExpr) (hb : "b" ∉ site.freeVars []) :=
  ShorMaskedInstance.calledSummary (ShorMultiplicationCtrlCompare.prepCapacity cmap)
    ShorMultiplicationCtrlCompare.operands site (prep_hygiene site hb)
    ShorMultiplicationCtrlCompare.operand_hygiene hb

def majorityScope (cmap : CMap) (site : GExpr) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationChain.majorityScope (ShorMultiplicationCtrlCompare.majorityCapacity cmap)
    (prepExit site)
    (ShorMultiplicationAdderEntry.site_hygiene _ (prepExit_free site "k" (by decide) hk))
    (prepExit_free site "k" (by decide) hk)

def inverseScope (cmap : CMap) (site : GExpr) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationInverseEntry.scope (ShorMultiplicationCtrlCompare.inverseCapacity cmap)
    (copyExit site) (ShorMulCtrlCopyEntry.scope (majorityExit site)).after.names
    (copyExit_free site "k" (by decide) hk)

def lastScope (cmap : CMap) (site : GExpr) (hb : "b" ∉ site.freeVars []) :=
  ShorMaskedInstance.calledSummary (ShorMultiplicationCtrlCompare.tailCapacity cmap)
    ShorMultiplicationCtrlCompare.operands (inverseExit site)
    (prep_hygiene _ (inverseExit_free site "b" (by decide) hb))
    ShorMultiplicationCtrlCompare.operand_hygiene (inverseExit_free site "b" (by decide) hb)

def bodyScope (cmap : CMap) (site : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 135
      ⟨site, []⟩ ShorMultiplicationCtrlCompare.target :=
  CitedScopeSummary.Summary.app (firstScope cmap site hb)
    (CitedScopeSummary.Summary.app (majorityScope cmap site hk)
      (CitedScopeSummary.Summary.app
        (CitedScopeSummary.Summary.app (ShorMulCtrlCopyEntry.scope (majorityExit site))
          (inverseScope cmap site hk)) (lastScope cmap site hb)))

noncomputable def firstAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) :=
  ShorMaskedInstance.calledAllocation (ShorMultiplicationCtrlCompare.prepCapacity cmap)
    ShorMultiplicationCtrlCompare.operands dim D R M off site record (prep_hygiene site hb)
    ShorMultiplicationCtrlCompare.operand_hygiene hb

noncomputable def majorityAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationChain.majorityAllocation (ShorMultiplicationCtrlCompare.majorityCapacity cmap)
    dim D R M off (prepExit site) (firstAllocation dim D R M cmap off site record hb).after.base
    (ShorMultiplicationAdderEntry.site_hygiene _ (prepExit_free site "k" (by decide) hk))
    (prepExit_free site "k" (by decide) hk)

noncomputable def copyAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMulCtrlCopyEntry.allocation dim D R M cmap off (majorityExit site)
    (majorityAllocation dim D R M cmap off site record hb hk).after.base

noncomputable def inverseAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationInverseEntry.allocation
    (ShorMultiplicationCtrlCompare.inverseCapacity
      (copyAllocation dim D R M cmap off site record hb hk).after.cmap)
    dim D R M off (copyExit site) (copyAllocation dim D R M cmap off site record hb hk).after.base
    (ShorMulCtrlCopyEntry.scope (majorityExit site)).after.names
    (copyExit_free site "k" (by decide) hk)

noncomputable def lastAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMaskedInstance.calledAllocation
    (ShorMultiplicationCtrlCompare.tailCapacity
      (inverseAllocation dim D R M cmap off site record hb hk).after.cmap)
    ShorMultiplicationCtrlCompare.operands dim D R M off (inverseExit site)
    (inverseAllocation dim D R M cmap off site record hb hk).after.base
    (prep_hygiene _ (inverseExit_free site "b" (by decide) hb))
    ShorMultiplicationCtrlCompare.operand_hygiene (inverseExit_free site "b" (by decide) hb)

noncomputable def bodyAllocation (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cmap⟩ (bodyScope cmap site hb hk).out :=
  CitedAllocationSummary.Summary.app (firstAllocation dim D R M cmap off site record hb)
    (CitedAllocationSummary.Summary.app (majorityAllocation dim D R M cmap off site record hb hk)
      (CitedAllocationSummary.Summary.app
        (CitedAllocationSummary.Summary.app (copyAllocation dim D R M cmap off site record hb hk)
          (inverseAllocation dim D R M cmap off site record hb hk))
        (lastAllocation dim D R M cmap off site record hb hk)))

def scope (cmap : CMap) (site : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 136
      ⟨site, []⟩ ShorMultiplicationCtrlCompare.parentTarget where
  out := (bodyScope cmap site hb hk).out
  after := (bodyScope cmap site hb hk).after
  records := (bodyScope cmap site hb hk).records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ ShorModCtrlCompare.targetGadget _
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by
      rw [← target_pin site]
      exact (bodyScope cmap site hb hk).scope)
  width := (bodyScope cmap site hb hk).width

noncomputable def allocation (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cmap⟩ (scope cmap site hb hk).out :=
  bodyAllocation dim D R M cmap off site record hb hk

theorem exits_match (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (scope cmap site hb hk).after = (called dim D R M cmap off site record hb hk).after ∧
    (allocation dim D R M cmap off site record hb hk).after =
      (called dim D R M cmap off site record hb hk).records := by
  constructor <;> qppm_kernel_rfl

theorem copy_map_retained (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (allocation dim D R M cmap off site record hb hk).after.cmap =
      (copyAllocation dim D R M cmap off site record hb hk).after.cmap := rfl

#verify_clean firstScope
#verify_clean majorityScope
#verify_clean inverseScope
#verify_clean lastScope
#verify_clean bodyScope
#verify_clean firstAllocation
#verify_clean majorityAllocation
#verify_clean copyAllocation
#verify_clean inverseAllocation
#verify_clean lastAllocation
#verify_clean bodyAllocation
#verify_clean scope
#verify_clean allocation
#verify_clean exits_match
#verify_clean copy_map_retained

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareEntry
