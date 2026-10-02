import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarryLoops

/-! Unconditional carry-loop layout summaries. Parent counting and allocation compose these
equations independently of physical admission, retaining the packet's exact exit metadata. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorControlledCarry (Kind)
open ShorLocalCallees (context)

def ascendingSummary (cap : Capacity) (length site : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 2)
      ⟨site, []⟩ (.forRangeH "k" (.lit 0) length (target .maj)) :=
  CitedScopeSummary.Summary.forRangeH (summary cap .maj (.lit 0)) (.lit 103)
    (by qppm_kernel_rfl) hygiene (summary cap .maj (ascendingInside site))

noncomputable def ascendingAllocation (cap : Capacity) (dim D R M : Nat)
    (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (ascendingSummary cap length site hygiene).out :=
  CitedAllocationSummary.Summary.forRangeH (summary cap .maj (ascendingInside site)).width
    (by qppm_kernel_rfl)
    (allocation cap .maj dim D R M off (ascendingInside site)
      (ascendingRecord cap length site record))

def descendingSummary (cap : Capacity) (kind : Kind) (length site : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 2)
      ⟨site, []⟩ (.forRangeDown "k" length (target kind)) :=
  CitedScopeSummary.Summary.forRangeDown (summary cap kind (.lit 0)) (.lit 103)
    (by cases kind <;> qppm_kernel_rfl) hygiene (summary cap kind (inside site))

noncomputable def descendingAllocation (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (descendingSummary cap kind length site hygiene).out :=
  CitedAllocationSummary.Summary.forRangeDown (summary cap kind (inside site)).width
    (by cases kind <;> qppm_kernel_rfl)
    (allocation cap kind dim D R M off (inside site)
      (recordInside cap kind length site record))

theorem ascending_scope_matches (cap : Capacity) (dim D R M : Nat)
    (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    (ascendingSummary cap length site hygiene).after =
      (ascending cap dim D R M off length site record hygiene).after := by
  qppm_kernel_rfl

theorem ascending_allocation_matches (cap : Capacity) (dim D R M : Nat)
    (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    (ascendingAllocation cap dim D R M off length site record hygiene).after =
      (ascending cap dim D R M off length site record hygiene).records := by
  qppm_kernel_rfl

theorem descending_scope_matches (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    (descendingSummary cap kind length site hygiene).after =
      (descending cap kind dim D R M off length site record hygiene).after := by
  cases kind <;> qppm_kernel_rfl

theorem descending_allocation_matches (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    (descendingAllocation cap kind dim D R M off length site record hygiene).after =
      (descending cap kind dim D R M off length site record hygiene).records := by
  cases kind <;> qppm_kernel_rfl

#verify_clean ascendingSummary
#verify_clean ascendingAllocation
#verify_clean descendingSummary
#verify_clean descendingAllocation
#verify_clean ascending_scope_matches
#verify_clean ascending_allocation_matches
#verify_clean descending_scope_matches
#verify_clean descending_allocation_matches

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry
