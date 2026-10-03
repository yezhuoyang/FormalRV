import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderEntry

/-! Adder layout evidence composes the two retained chain summaries without traversing the
expanded call tree. The same exact exits are used by the quantum compilation packet. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderEntry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)
open ShorMultiplicationCarry (Capacity)
open ShorMultiplicationChain

def bodyScope (cap : Capacity) (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 4)
      ⟨site, []⟩ bodyTarget :=
  CitedScopeSummary.Summary.app (majorityScope cap site (site_hygiene site hs) hs)
    (unmajorityScope cap (nextSite site)
      (site_hygiene _ (nextSite_free site hs)) (nextSite_free site hs))

noncomputable def bodyAllocation (cap : Capacity) (dim D R M : Nat)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (bodyScope cap site hs).out :=
  CitedAllocationSummary.Summary.app
    (majorityAllocation cap dim D R M off site record (site_hygiene site hs) hs)
    (unmajorityAllocation cap dim D R M off (nextSite site)
      (majorityAllocation cap dim D R M off site record (site_hygiene site hs) hs).after.base
      (site_hygiene _ (nextSite_free site hs)) (nextSite_free site hs))

def scope (cap : Capacity) (site : GExpr) (hs : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 5)
      ⟨site, []⟩ ShorMultiplicationAdder.target where
  out := (bodyScope cap site hs).out
  after := (bodyScope cap site hs).after
  records := (bodyScope cap site hs).records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ ShorAdder.targetGadget _
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by
      rw [← target_pin site]
      exact (bodyScope cap site hs).scope)
  width := (bodyScope cap site hs).width

noncomputable def allocation (cap : Capacity) (dim D R M : Nat)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (scope cap site hs).out :=
  bodyAllocation cap dim D R M off site record hs

theorem exits_match (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) :
    (scope cap site hs).after = (called cap dim D R M off site record hs).after ∧
    (allocation cap dim D R M off site record hs).after =
      (called cap dim D R M off site record hs).records := by
  constructor <;> qppm_kernel_rfl

theorem preserves_map (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hs : "k" ∉ site.freeVars []) :
    (allocation cap dim D R M off site record hs).after.cmap = cap.cmap := rfl

#verify_clean bodyScope
#verify_clean bodyAllocation
#verify_clean scope
#verify_clean allocation
#verify_clean exits_match
#verify_clean preserves_map

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationAdderEntry
