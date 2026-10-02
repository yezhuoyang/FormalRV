import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationChainSyntax

/-! Carry-chain calls with explicit syntactic entries and independent layout evidence. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationChain

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)
open ShorMultiplicationCarry (Capacity)

noncomputable def majority (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) (cap.sf + 3) (cap.tf + 3)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      ShorMultiplicationAdder.majoritySource ShorMultiplicationAdder.majorityTarget :=
  CitedPacketDraft.callWithEntryBodies
    (g := ShorMajorityChain.gadget) (pg := ShorMajorityChain.parentGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (CitedPacketDraft.ofDraft
      (ShorMultiplicationCarry.ascending cap dim D R M off (.var "bits") site record hy))
    rfl rfl majority_source_pin (majority_target_pin site hs)

noncomputable def unmajority (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) (cap.sf + 3) (cap.tf + 3)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      ShorMultiplicationAdder.umaSource ShorMultiplicationAdder.umaTarget :=
  CitedPacketDraft.callWithEntryBodies
      (g := ShorCarryChain.gadget .unmajority) (pg := ShorCarryChain.parentGadget .unmajority)
      (by qppm_kernel_rfl) (by qppm_kernel_rfl)
      (CitedPacketDraft.ofDraft (CitedCallDraft.ofBackward
        (ShorMultiplicationCarry.descending cap .uma dim D R M off (.var "bits") site record hy)))
      rfl rfl unmajority_source_pin (unmajority_target_pin site hs)

def majorityScope (cap : Capacity) (site : GExpr)
    (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 3)
      ⟨site, []⟩ ShorMultiplicationAdder.majorityTarget where
  out := (ShorMultiplicationCarry.ascendingSummary cap (.var "bits") site hy).out
  after := (ShorMultiplicationCarry.ascendingSummary cap (.var "bits") site hy).after
  records := (ShorMultiplicationCarry.ascendingSummary cap (.var "bits") site hy).records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _ ShorMajorityChain.parentGadget _
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by
      rw [← majority_target_pin site hs]
      exact (ShorMultiplicationCarry.ascendingSummary cap (.var "bits") site hy).scope)
  width := (ShorMultiplicationCarry.ascendingSummary cap (.var "bits") site hy).width

def unmajorityScope (cap : Capacity) (site : GExpr)
    (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 3)
      ⟨site, []⟩ ShorMultiplicationAdder.umaTarget where
  out := (ShorMultiplicationCarry.descendingSummary cap .uma (.var "bits") site hy).out
  after := (ShorMultiplicationCarry.descendingSummary cap .uma (.var "bits") site hy).after
  records := (ShorMultiplicationCarry.descendingSummary cap .uma (.var "bits") site hy).records
  scope := ScopedCallBoundary.inline_id _ _ _ _ _ _ _ _
    (ShorCarryChain.parentGadget .unmajority) _
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by
      rw [← unmajority_target_pin site hs]
      exact (ShorMultiplicationCarry.descendingSummary cap .uma (.var "bits") site hy).scope)
  width := (ShorMultiplicationCarry.descendingSummary cap .uma (.var "bits") site hy).width

noncomputable def majorityAllocation (cap : Capacity) (dim D R M : Nat)
    (off site record : GExpr) (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (majorityScope cap site hy hs).out :=
  ShorMultiplicationCarry.ascendingAllocation cap dim D R M off (.var "bits") site record hy

noncomputable def unmajorityAllocation (cap : Capacity) (dim D R M : Nat)
    (off site record : GExpr) (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (unmajorityScope cap site hy hs).out :=
  ShorMultiplicationCarry.descendingAllocation cap .uma dim D R M
    off (.var "bits") site record hy

theorem majority_exits (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) :
    (majorityScope cap site hy hs).after = (majority cap dim D R M off site record hy hs).after ∧
    (majorityAllocation cap dim D R M off site record hy hs).after =
      (majority cap dim D R M off site record hy hs).records := by
  constructor
  · exact ShorMultiplicationCarry.ascending_scope_matches cap dim D R M
      off (.var "bits") site record hy
  · exact ShorMultiplicationCarry.ascending_allocation_matches cap dim D R M
      off (.var "bits") site record hy

theorem unmajority_exits (cap : Capacity) (dim D R M : Nat) (off site record : GExpr)
    (hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true)
    (hs : "k" ∉ site.freeVars []) :
    (unmajorityScope cap site hy hs).after =
      (unmajority cap dim D R M off site record hy hs).after ∧
    (unmajorityAllocation cap dim D R M off site record hy hs).after =
      (unmajority cap dim D R M off site record hy hs).records := by
  constructor
  · exact ShorMultiplicationCarry.descending_scope_matches cap .uma dim D R M
      off (.var "bits") site record hy
  · exact ShorMultiplicationCarry.descending_allocation_matches cap .uma dim D R M
      off (.var "bits") site record hy

#verify_clean majority
#verify_clean unmajority
#verify_clean majorityScope
#verify_clean unmajorityScope
#verify_clean majorityAllocation
#verify_clean unmajorityAllocation
#verify_clean majority_exits
#verify_clean unmajority_exits

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationChain
