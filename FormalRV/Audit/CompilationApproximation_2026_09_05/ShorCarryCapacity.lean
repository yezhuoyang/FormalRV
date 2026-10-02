import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondSubContracts

/-! Carry loop assembly at caller-supplied trip bounds and private entry positions.
The existing local run and loop rules retain all generated admission conditions. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryCapacity

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open ShorLocalCallees (context)
open ShorControlledCarry (Kind name)
open ShorCarryChain (args)

open ShorCarryLoopFamily (sourceBody targetBody localRun localTarget scopedBody)

/-- Only syntax-scoping equations are supplied; physical and source-depth checks remain. -/
structure Capacity where
  sf : Nat
  tf : Nat
  cmap : CMap := []
  runScope : ∀ kind site,
    inlineAt ShorCompileStages.resolvedGs tf site [] (localTarget kind site) =
      some (scopedBody kind site)
  leafScope : ∀ kind site,
    inlineAt ShorCompileStages.resolvedGs (tf + 1) site [] (targetBody kind) =
      some ((scopedBody kind site).1, (scopedBody kind site).2.1, [])

noncomputable def localDraft (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (site record : GExpr) :
    CitedBackwardDraft.Draft (context dim D R M) cap.sf cap.tf
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0) (localRun kind) (localTarget kind site) :=
  CitedBackwardDraft.runAt (context dim D R M) cap.sf cap.tf ⟨site, []⟩
    ⟨(scopedBody kind site).2.1, (scopedBody kind site).2.2⟩ ⟨record, cap.cmap⟩
    (.lit 0) site (localRun kind) (localTarget kind site)
    (by cases kind <;> qppm_kernel_rfl) (by
      change inlineAt ShorCompileStages.resolvedGs cap.tf site [] (localTarget kind site) = _
      rw [cap.runScope]
      cases kind <;> qppm_kernel_rfl)

noncomputable def leaf (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (site record : GExpr) :
    CitedBackwardDraft.Draft (context dim D R M) (cap.sf + 1) (cap.tf + 1)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0) (sourceBody kind) (targetBody kind) :=
  CitedBackwardDraft.call (g := ShorCarryFamily.gadget kind)
    (pg := ShorCarryFamily.targetGadget kind)
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (localDraft cap kind dim D R M site record)

def summary (cap : Capacity) (kind : Kind) (site : GExpr) :
    CitedScopeSummary.Summary ShorCompileStages.resolvedGs (cap.tf + 1)
      ⟨site, []⟩ (targetBody kind) where
  out := (scopedBody kind site).1
  after := ⟨(scopedBody kind site).2.1, []⟩
  records := mWidth (scopedBody kind site).1
  scope := cap.leafScope kind site
  width := rfl

noncomputable def allocation (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (site record : GExpr) :
    CitedAllocationSummary.Summary ((context dim D R M).cfgAt (.lit 0))
      ⟨record, cap.cmap⟩ (summary cap kind site).out := by
  have shape : ScopedCheckedRun.target site (localRun kind) = (summary cap kind site).out := by
    cases kind <;> qppm_kernel_rfl
  exact shape ▸ CitedAllocationSummary.run ((context dim D R M).cfgAt (.lit 0))
    ⟨record, cap.cmap⟩ site (localRun kind) (by cases kind <;> qppm_kernel_rfl)

def inside (site : GExpr) : GExpr := addIndex site (mulIndex (.var "k") (.lit 103))

def recordInside (cap : Capacity) (kind : Kind) (length site record : GExpr) : GExpr :=
  .add record (.mul (.var "k") (recordPitch "k" length (summary cap kind (inside site)).records))

noncomputable def downLayout (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (length site record : GExpr) (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    DownLayout ShorCompileStages.resolvedGs (cap.tf + 1) ((context dim D R M).cfgAt (.lit 0))
      ⟨site, []⟩ ⟨record, cap.cmap⟩ "k" length (targetBody kind) :=
  CitedAllocationSummary.downLayout (summary cap kind (.lit 0)) (.lit 103)
    (by cases kind <;> qppm_kernel_rfl) hygiene (summary cap kind (inside site))
    (by cases kind <;> qppm_kernel_rfl)
    (allocation cap kind dim D R M (inside site) (recordInside cap kind length site record))

noncomputable def descending (cap : Capacity) (kind : Kind) (dim D R M : Nat)
    (length site record : GExpr) (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    CitedBackwardDraft.Draft (context dim D R M) (cap.sf + 2) (cap.tf + 2)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0)
      (.forRangeDown "k" length (sourceBody kind))
      (.forRangeDown "k" length (targetBody kind)) :=
  CitedBackwardDraft.forRangeDown (downLayout cap kind dim D R M length site record hygiene)
    (leaf cap kind dim D R M (inside site) (recordInside cap kind length site record))
    (by cases kind <;> qppm_kernel_rfl) (by cases kind <;> qppm_kernel_rfl)
    (fun env ↦ R + record.eval env []) (fun _ ↦ 309)

def ascendingInside (site : GExpr) : GExpr :=
  addIndex site (mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103))

def ascendingRecord (cap : Capacity) (length site record : GExpr) : GExpr :=
  .add record (.mul (.sub (.var "k") (.lit 0))
    (recordPitch "k" length (summary cap .maj (ascendingInside site)).records))

noncomputable def ascendingLayout (cap : Capacity) (dim D R M : Nat) (length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    LoopLayout ShorCompileStages.resolvedGs (cap.tf + 1) ((context dim D R M).cfgAt (.lit 0))
      ⟨site, []⟩ ⟨record, cap.cmap⟩ "k" (.lit 0) length (targetBody .maj) :=
  CitedAllocationSummary.loopLayout (summary cap .maj (.lit 0)) (.lit 103)
    (by qppm_kernel_rfl) hygiene (summary cap .maj (ascendingInside site))
    (by qppm_kernel_rfl)
    (allocation cap .maj dim D R M (ascendingInside site) (ascendingRecord cap length site record))

noncomputable def ascending (cap : Capacity) (dim D R M : Nat) (length site record : GExpr)
    (hygiene : loopLayoutOK "k" (.lit 0) site (.lit 103) = true) :
    CitedCallDraft.Draft (context dim D R M) (cap.sf + 2) (cap.tf + 2)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0)
      (.forRangeH "k" (.lit 0) length (sourceBody .maj))
      (.forRangeH "k" (.lit 0) length (targetBody .maj)) :=
  CitedLoopDraft.assembleChecked true (ascendingLayout cap dim D R M length site record hygiene)
    (CitedCallDraft.ofBackward
      (leaf cap .maj dim D R M (ascendingInside site) (ascendingRecord cap length site record)))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

/-- The original carry recursion limits with an arbitrary preserved record-name map. -/
def standard (cmap : CMap) : Capacity where
  sf := 15
  tf := 125
  cmap := cmap
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

#verify_clean standard

/-- Capacity required by the early majority stage of a five-statement comparison. -/
def comparison : Capacity where
  sf := 17
  tf := 127
  runScope := by intro kind site; cases kind <;> qppm_kernel_rfl
  leafScope := by intro kind site; cases kind <;> qppm_kernel_rfl

#verify_clean comparison

#verify_clean localDraft
#verify_clean leaf
#verify_clean summary
#verify_clean allocation
#verify_clean downLayout
#verify_clean descending
#verify_clean ascendingLayout
#verify_clean ascending

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryCapacity

