import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorDescendingTypedCache

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalMultiplicationCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc CitedCallSemantics ContextualAllocation
open ShorControlledCarry (Kind name)
open ShorLocalCallees (context)
def cell : GExpr := .add (.lit 2) (.mul (.lit 2) (.var "k"))

def args : List GExpr :=
  [cell, .add cell (.lit 1), .add cell (.lit 2),
    ShorMultiplication.localControl, ShorMultiplication.localScratch]

def source (kind : Kind) : Circ := .call (name kind) args MapExpr.idM

def target (kind : Kind) : QParamPPMAST := .call (name kind) args MapExpr.idM

def body (kind : Kind) : Circ :=
  ScopedCallBoundary.sourceBody (ShorCarryFamily.gadget kind) args

def bodyTarget (kind : Kind) (site : GExpr) : QParamPPMAST :=
  ScopedCallBoundary.targetBody (ShorCarryFamily.targetGadget kind) args site

def scopedBody (kind : Kind) (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt ShorCompileStages.resolvedGs 130 site [] (bodyTarget kind site)).get
    (by cases kind <;> qppm_kernel_rfl)

structure Capacity where
  sf : Nat
  tf : Nat
  cmap : CMap := []
  runScope : ∀ kind site,
    inlineAt ShorCompileStages.resolvedGs tf site [] (bodyTarget kind site) =
      some (scopedBody kind site)
  leafScope : ∀ kind site,
    inlineAt ShorCompileStages.resolvedGs (tf + 1) site [] (target kind) =
      some ((scopedBody kind site).1, (scopedBody kind site).2.1, [])

def standard (cmap : CMap) : Capacity where
  sf := 20
  tf := 130
  cmap := cmap
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

noncomputable def bodyDraft (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) :
    CitedBackwardDraft.Draft (context dim D R M) cap.sf cap.tf
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off (body kind) (bodyTarget kind site) :=
  CitedBackwardDraft.runAt (context dim D R M) cap.sf cap.tf ⟨site, []⟩
    ⟨(scopedBody kind site).2.1, (scopedBody kind site).2.2⟩ ⟨record, cap.cmap⟩
    off site (body kind) (bodyTarget kind site)
    (by cases kind <;> qppm_kernel_rfl) (by
      change inlineAt ShorCompileStages.resolvedGs cap.tf site [] (bodyTarget kind site) = _
      rw [cap.runScope]
      cases kind <;> qppm_kernel_rfl)

noncomputable def draft (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (off site record : GExpr) :
    CitedBackwardDraft.Draft (context dim D R M) (cap.sf + 1) (cap.tf + 1)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off (source kind) (target kind) :=
  CitedBackwardDraft.call (g := ShorCarryFamily.gadget kind)
    (pg := ShorCarryFamily.targetGadget kind)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (bodyDraft cap kind dim D R M off site record)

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

#verify_clean standard
#verify_clean draft
#verify_clean descending
#verify_clean descendingSummary
#verify_clean descendingAllocation
#verify_clean descending_scope_matches
#verify_clean descending_allocation_matches
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorLocalMultiplicationCarry