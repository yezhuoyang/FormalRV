import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationMasked
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceSummaries

/-! Actual multiplication operands at arbitrary syntactic caller entries. Scope and
allocation evidence remain available independently of the packet's admission conditions. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationMasked

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc
open ShorLocalCallees (context)

noncomputable def draftAt (cap : ShorMaskedInstance.Capacity) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true)
    (hs : "b" ∉ site.freeVars []) :
    CitedPacketDraft.Draft (context dim D R M) (cap.sf + 3) (cap.tf + 3)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      (.call "!ctl!prepMasked" (ShorMaskedInstance.args operands) MapExpr.idM)
      (.call "!ctl!prepMasked" (ShorMaskedInstance.args operands) MapExpr.idM) :=
  ShorMaskedInstance.called cap operands dim D R M off site record hygiene operand_hygiene hs

def scopeAt (cap : ShorMaskedInstance.Capacity) (site : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true)
    (hs : "b" ∉ site.freeVars []) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 3)
      ⟨site, []⟩ (.call "!ctl!prepMasked" (ShorMaskedInstance.args operands) MapExpr.idM) :=
  ShorMaskedInstance.calledSummary cap operands site hygiene operand_hygiene hs

noncomputable def allocationAt (cap : ShorMaskedInstance.Capacity) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true)
    (hs : "b" ∉ site.freeVars []) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (scopeAt cap site hygiene hs).out :=
  ShorMaskedInstance.calledAllocation cap operands dim D R M off site record
    hygiene operand_hygiene hs

theorem original_entry (dim D R M : Nat) (cmap : CMap) :
    draftAt (ShorMaskedInstance.standard 23 cmap) dim D R M
      (.var "offset") (.var "site") (.var "record")
      (by qppm_kernel_rfl) (by decide) = draft dim D R M cmap := rfl

theorem scope_matches (cap : ShorMaskedInstance.Capacity) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true)
    (hs : "b" ∉ site.freeVars []) :
    (scopeAt cap site hygiene hs).after =
      (draftAt cap dim D R M off site record hygiene hs).after := by
  qppm_kernel_rfl

theorem allocation_matches (cap : ShorMaskedInstance.Capacity) (dim D R M : Nat)
    (off site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true)
    (hs : "b" ∉ site.freeVars []) :
    (allocationAt cap dim D R M off site record hygiene hs).after =
      (draftAt cap dim D R M off site record hygiene hs).records := by
  qppm_kernel_rfl

#verify_clean draftAt
#verify_clean scopeAt
#verify_clean allocationAt
#verify_clean original_entry
#verify_clean scope_matches
#verify_clean allocation_matches

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationMasked
