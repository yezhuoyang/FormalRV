import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAddFirstContracts

/-! Controlled constant-preparation cells at explicit caller allocation entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantFamily

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open ShorLocalCallees (context)

def cell : Circ :=
  .CX (.var "__cw")
    (.add (.add (.var "base") (.mul (.lit 2) (.var "b"))) (.lit 2))

def emittedCell : QParamPPMAST :=
  (match (ShorControlledPrep.targetGadget .constant).body with
    | .forRange _ _ _ (.ite _ body _) => some body
    | _ => none).get (by qppm_kernel_rfl)

def targetCell : QParamPPMAST := emittedCell

def scopedCell (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt ShorCompileStages.resolvedGs 133 site [] targetCell).get
    (by qppm_kernel_rfl)

/-- Capacity witnesses concern syntax only; physical admission remains generated. -/
structure Capacity where
  sf : Nat
  tf : Nat
  cmap : CMap := []
  runScope : ∀ site,
    inlineAt ShorCompileStages.resolvedGs tf site [] targetCell =
      some (scopedCell site)
  skipScope : ∀ site,
    inlineAt ShorCompileStages.resolvedGs tf site [] .nop = some (.nop, site, [])

def comparisonPrefix (cmap : CMap) : Capacity where
  sf := 22
  tf := 132
  cmap := cmap
  runScope := by intro site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

def comparisonTail (cmap : CMap) : Capacity where
  sf := 19
  tf := 130
  cmap := cmap
  runScope := by intro site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

noncomputable def run (cap : Capacity) (dim D R M : Nat)
    (site record : GExpr) :
    CitedCallDraft.Draft (context dim D R M) cap.sf cap.tf
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0) cell targetCell :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.runAt (context dim D R M) cap.sf cap.tf ⟨site, []⟩
      ⟨(scopedCell site).2.1, (scopedCell site).2.2⟩ ⟨record, cap.cmap⟩
      (.lit 0) site cell targetCell
      (by qppm_kernel_rfl) (by
        change inlineAt ShorCompileStages.resolvedGs cap.tf site [] targetCell = _
        rw [cap.runScope]
        qppm_kernel_rfl))

noncomputable def skip (cap : Capacity) (dim D R M : Nat) (site record : GExpr) :
    CitedCallDraft.Draft (context dim D R M) cap.sf cap.tf
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0) .skip .nop :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.runAt (context dim D R M) cap.sf cap.tf ⟨site, []⟩
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0) site .skip .nop rfl (by
        change inlineAt ShorCompileStages.resolvedGs cap.tf site [] .nop = _
        rw [cap.skipScope]
        qppm_kernel_rfl))

def guard (value : GExpr) : GPred := .testBit value (.var "b")

def sourceBody (value : GExpr) : Circ :=
  .ite (guard value) cell .skip

def targetBody (value : GExpr) : QParamPPMAST :=
  .ite (guard value) targetCell .nop

noncomputable def branch (cap : Capacity) (dim D R M : Nat)
    (value site record : GExpr) :
    CitedCallDraft.Draft (context dim D R M) (cap.sf + 1) (cap.tf + 1)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0) (sourceBody value) (targetBody value) :=
  CitedCallDraft.ite (guard value) (run cap dim D R M site record)
    (skip cap dim D R M (run cap dim D R M site record).after.next
      (run cap dim D R M site record).records.base)

#verify_clean comparisonPrefix
#verify_clean comparisonTail
#verify_clean run
#verify_clean skip
#verify_clean branch

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantFamily
