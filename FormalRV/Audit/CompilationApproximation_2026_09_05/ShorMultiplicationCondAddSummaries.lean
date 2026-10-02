import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddEntry

/-! Unconditional conditional-addition layouts, composed from the three retained children.
Counting and allocation do not require any physical-admission assumption. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)

def firstScope (cmap : CMap) (site : GExpr) (hb : "b" ∉ site.freeVars []) :=
  ShorMultiplicationMasked.scopeAt (ShorMaskedInstance.standard 23 cmap)
    site (prep_hygiene site hb) hb

def middleScope (cmap : CMap) (site : GExpr) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationAdderEntry.scope (ShorMultiplicationCarry.standard cmap)
    (prepExit site) (prepExit_free site "k" (by decide) hk)

def lastScope (cmap : CMap) (site : GExpr) (hb : "b" ∉ site.freeVars []) :=
  ShorMultiplicationMasked.scopeAt (ShorMultiplicationCondAdd.tailCapacity cmap)
    (adderExit site) (prep_hygiene _ (adderExit_free site "b" (by decide) hb))
    (adderExit_free site "b" (by decide) hb)

def bodyScope (cmap : CMap) (site : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 137
      ⟨site, []⟩ ShorMultiplicationCondAdd.target :=
  CitedScopeSummary.Summary.app (firstScope cmap site hb)
    (CitedScopeSummary.Summary.app (middleScope cmap site hk) (lastScope cmap site hb))

noncomputable def firstAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) :=
  ShorMultiplicationMasked.allocationAt (ShorMaskedInstance.standard 23 cmap)
    dim D R M off site record (prep_hygiene site hb) hb

noncomputable def middleAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationAdderEntry.allocation (ShorMultiplicationCarry.standard cmap)
    dim D R M off (prepExit site) (firstAllocation dim D R M cmap off site record hb).after.base
    (prepExit_free site "k" (by decide) hk)

noncomputable def lastAllocation (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :=
  ShorMultiplicationMasked.allocationAt (ShorMultiplicationCondAdd.tailCapacity cmap)
    dim D R M off (adderExit site)
    (middleAllocation dim D R M cmap off site record hb hk).after.base
    (prep_hygiene _ (adderExit_free site "b" (by decide) hb))
    (adderExit_free site "b" (by decide) hb)

noncomputable def bodyAllocation (dim D R M : Nat) (cmap : CMap) (off site record : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cmap⟩ (bodyScope cmap site hb hk).out :=
  CitedAllocationSummary.Summary.app (firstAllocation dim D R M cmap off site record hb)
    (CitedAllocationSummary.Summary.app (middleAllocation dim D R M cmap off site record hb hk)
      (lastAllocation dim D R M cmap off site record hb hk))

def scope (cmap : CMap) (site : GExpr)
    (hb : "b" ∉ site.freeVars []) (hk : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs 138
      ⟨site, []⟩ ShorMultiplicationCondAdd.parentTarget where
  out := (bodyScope cmap site hb hk).out
  after := (bodyScope cmap site hb hk).after
  records := (bodyScope cmap site hb hk).records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ ShorModAdd.targetGadget _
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
#verify_clean scope
#verify_clean allocation
#verify_clean exits_match
#verify_clean preserves_map

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddEntry
