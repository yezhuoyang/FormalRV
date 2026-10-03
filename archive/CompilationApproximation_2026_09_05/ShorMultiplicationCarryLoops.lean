import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry

/-! Retained ascending and descending carry loops at multiplication's actual base. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorControlledCarry (Kind)
open ShorLocalCallees (context)

def summary (cap : Capacity) (kind : Kind) (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 1)
      ⟨site, []⟩ (target kind) where
  out := (scopedBody kind site).1
  after := ⟨(scopedBody kind site).2.1, []⟩
  records := mWidth (scopedBody kind site).1
  scope := cap.leafScope kind site
  width := rfl

noncomputable def allocation (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt off)
      ⟨record, cap.cmap⟩ (summary cap kind site).out := by
  have shape : ScopedCheckedRun.target site (body kind) = (summary cap kind site).out := by
    cases kind <;> qppm_kernel_rfl
  exact (CitedAllocationSummary.run ((context dim D R M).cfgAt off)
    ⟨record, cap.cmap⟩ site (body kind) (by cases kind <;> qppm_kernel_rfl)).retarget shape

def inside (site : GExpr) : GExpr := addIndex site (mulIndex (.var "k") (.lit 103))

def recordInside (cap : Capacity) (kind : Kind) (length site record : GExpr) : GExpr :=
  .add record (.mul (.var "k") (recordPitch "k" length (summary cap kind (inside site)).records))

noncomputable def downLayout (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off length site record : GExpr) (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    DownLayout ShorCompileStages.resolvedGs (cap.tf + 1) ((context dim D R M).cfgAt off)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ "k" length (target kind) :=
  CitedAllocationSummary.downLayout (summary cap kind (.lit 0)) (.lit 103)
    (by cases kind <;> qppm_kernel_rfl) hygiene (summary cap kind (inside site))
    (by cases kind <;> qppm_kernel_rfl)
    (allocation cap kind dim D R M off (inside site) (recordInside cap kind length site record))

noncomputable def descending (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off length site record : GExpr) (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    CitedBackwardDraft.Draft (context dim D R M) (cap.sf + 2) (cap.tf + 2)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      (.forRangeDown "k" length (source kind))
      (.forRangeDown "k" length (target kind)) :=
  CitedBackwardDraft.forRangeDown (downLayout cap kind dim D R M off length site record hygiene)
    (draft cap kind dim D R M off (inside site) (recordInside cap kind length site record))
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (fun env ↦ R + record.eval env []) (fun _ ↦ 309)

def ascendingInside (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103))

def ascendingRecord (cap : Capacity) (length site record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "k") (.lit 0))
    (recordPitch "k" length (summary cap .maj (ascendingInside site)).records))

noncomputable def ascendingLayout (cap : Capacity) (dim D R M : Nat)
    (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    LoopLayout ShorCompileStages.resolvedGs (cap.tf + 1) ((context dim D R M).cfgAt off)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ "k" (.lit 0) length (target .maj) :=
  CitedAllocationSummary.loopLayout (summary cap .maj (.lit 0)) (.lit 103)
    (by qppm_kernel_rfl) hygiene (summary cap .maj (ascendingInside site))
    (by qppm_kernel_rfl)
    (allocation cap .maj dim D R M off (ascendingInside site)
      (ascendingRecord cap length site record))

noncomputable def ascending (cap : Capacity) (dim D R M : Nat) (off length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    CitedCallDraft.Draft (context dim D R M) (cap.sf + 2) (cap.tf + 2)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off
      (.forRangeH "k" (.lit 0) length (source .maj))
      (.forRangeH "k" (.lit 0) length (target .maj)) :=
  CitedLoopDraft.assembleChecked true
    (ascendingLayout cap dim D R M off length site record hygiene)
    (CitedCallDraft.ofBackward
      (draft cap .maj dim D R M off (ascendingInside site)
      (ascendingRecord cap length site record)))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean summary
#verify_clean allocation
#verify_clean downLayout
#verify_clean descending
#verify_clean ascendingLayout
#verify_clean ascending

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCarry
