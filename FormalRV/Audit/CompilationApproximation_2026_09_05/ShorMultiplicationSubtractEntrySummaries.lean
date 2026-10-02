import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntry

/-! Unconditional subtraction layouts, composed from the three retained children.
Counting and allocation do not require any physical-admission assumption. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)
open ShorMultiplicationCondAddEntry
  (prepExit adderExit prepExit_free adderExit_free prep_hygiene)

def firstScope (cmap : CMap) (site : GExpr) (hb : "b" ∉ site.freeVars []) :=
  ShorMaskedInstance.calledSummary (ShorMultiplicationSubtract.prepCapacity cmap)
    ShorMultiplicationSubtract.operands site (prep_hygiene site hb)
    ShorMultiplicationSubtract.operand_hygiene hb

def middleScope (cmap : CMap) (site : GExpr) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationAdderEntry.scope (ShorMultiplicationSubtract.carryCapacity cmap)
    (prepExit site) (prepExit_free site "k" (by decide) hk)

def lastScope (cmap : CMap) (site : GExpr) (hb : "b" ∉ site.freeVars []) :=
  ShorMaskedInstance.calledSummary (ShorMultiplicationSubtract.tailCapacity cmap)
    ShorMultiplicationSubtract.operands (adderExit site)
    (prep_hygiene _ (adderExit_free site "b" (by decide) hb))
    ShorMultiplicationSubtract.operand_hygiene (adderExit_free site "b" (by decide) hb)

def bodyScope (cmap : CMap) (site : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 134
      ⟨site, []⟩ ShorMultiplicationSubtract.target :=
  CitedScopeSummary.Summary.app (firstScope cmap site hb)
    (CitedScopeSummary.Summary.app (middleScope cmap site hk) (lastScope cmap site hb))

noncomputable def firstAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) :=
  ShorMaskedInstance.calledAllocation (ShorMultiplicationSubtract.prepCapacity cmap)
    ShorMultiplicationSubtract.operands dim D R M off site record (prep_hygiene site hb)
    ShorMultiplicationSubtract.operand_hygiene hb

noncomputable def middleAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationAdderEntry.allocation (ShorMultiplicationSubtract.carryCapacity cmap)
    dim D R M off (prepExit site) (firstAllocation dim D R M cmap off site record hb).after.base
    (prepExit_free site "k" (by decide) hk)

noncomputable def lastAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMaskedInstance.calledAllocation (ShorMultiplicationSubtract.tailCapacity cmap)
    ShorMultiplicationSubtract.operands dim D R M off (adderExit site)
    (middleAllocation dim D R M cmap off site record hb hk).after.base
    (prep_hygiene _ (adderExit_free site "b" (by decide) hb))
    ShorMultiplicationSubtract.operand_hygiene (adderExit_free site "b" (by decide) hb)

noncomputable def bodyAllocation (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cmap⟩ (bodyScope cmap site hb hk).out :=
  CitedAllocationSummary.Summary.app (firstAllocation dim D R M cmap off site record hb)
    (CitedAllocationSummary.Summary.app (middleAllocation dim D R M cmap off site record hb hk)
      (lastAllocation dim D R M cmap off site record hb hk))

def additionScope (cmap : CMap) (site : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 135
      ⟨site, []⟩ ShorMultiplicationSubtract.additionTarget where
  out := (bodyScope cmap site hb hk).out
  after := (bodyScope cmap site hb hk).after
  records := (bodyScope cmap site hb hk).records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ ShorCondAdd.targetGadget _
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by
      rw [← target_pin site]
      exact (bodyScope cmap site hb hk).scope)
  width := (bodyScope cmap site hb hk).width

def scope (cmap : CMap) (site : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 136
      ⟨site, []⟩ ShorMultiplicationSubtract.parentTarget where
  out := (additionScope cmap site hb hk).out
  after := (additionScope cmap site hb hk).after
  records := (additionScope cmap site hb hk).records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ ShorModSubtract.targetGadget _
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by
      rw [← addition_target_pin site]
      exact (additionScope cmap site hb hk).scope)
  width := (additionScope cmap site hb hk).width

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

theorem preserves_map (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    (allocation dim D R M cmap off site record hb hk).after.cmap = cmap := rfl

#verify_clean firstScope
#verify_clean middleScope
#verify_clean lastScope
#verify_clean bodyScope
#verify_clean firstAllocation
#verify_clean middleAllocation
#verify_clean lastAllocation
#verify_clean bodyAllocation
#verify_clean additionScope
#verify_clean scope
#verify_clean allocation
#verify_clean exits_match
#verify_clean preserves_map

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractEntry
