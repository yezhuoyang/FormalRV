import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCompareContracts

/-! Controlled masked-preparation cells at explicit caller allocation entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedFamily

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open ShorLocalCallees (context)

inductive Role where
  | flag | ctrl

def wire : Role → GExpr
  | .flag => .var "flag"
  | .ctrl => .var "ctrl"

def cell (role : Role) : Circ :=
  .CCX (.var "__cw") (wire role)
    (.add (.add (.var "base") (.mul (.lit 2) (.var "b"))) (.lit 2))

def emittedCell : QParamPPMAST :=
  (match (ShorControlledPrep.targetGadget .masked).body with
    | .forRange _ _ _ (.ite _ body _) => some body
    | _ => none).get (by qppm_kernel_rfl)

def targetCell : Role → QParamPPMAST
  | .flag => emittedCell
  | .ctrl => emittedCell.substEWithAvoid [] [("flag", .var "ctrl")]

def scopedCell (role : Role) (site : GExpr) : QParamPPMAST × GExpr × AMap :=
  (inlineAt ShorCompileStages.resolvedGs 133 site [] (targetCell role)).get
    (by cases role <;> qppm_kernel_rfl)

/-- Capacity witnesses concern syntax only; physical admission remains generated. -/
structure Capacity where
  sf : Nat
  tf : Nat
  cmap : CMap := []
  runScope : ∀ role site,
    inlineAt ShorCompileStages.resolvedGs tf site [] (targetCell role) =
      some (scopedCell role site)
  skipScope : ∀ site,
    inlineAt ShorCompileStages.resolvedGs tf site [] .nop = some (.nop, site, [])

def modularAddition (cmap : CMap) : Capacity where
  sf := 23
  tf := 133
  cmap := cmap
  runScope := by intro role site; cases role <;> qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

def comparisonTail (cmap : CMap) : Capacity where
  sf := 15
  tf := 126
  cmap := cmap
  runScope := by intro role site; cases role <;> qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

noncomputable def run (cap : Capacity) (role : Role) (dim D R M : Nat)
    (site record : GExpr) :
    CitedCallDraft.Draft (context dim D R M) cap.sf cap.tf
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0) (cell role) (targetCell role) :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.runAt (context dim D R M) cap.sf cap.tf ⟨site, []⟩
      ⟨(scopedCell role site).2.1, (scopedCell role site).2.2⟩ ⟨record, cap.cmap⟩
      (.lit 0) site (cell role) (targetCell role)
      (by cases role <;> qppm_kernel_rfl) (by
        change inlineAt ShorCompileStages.resolvedGs cap.tf site [] (targetCell role) = _
        rw [cap.runScope]
        cases role <;> qppm_kernel_rfl))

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

def sourceBody (role : Role) (value : GExpr) : Circ :=
  .ite (guard value) (cell role) .skip

def targetBody (role : Role) (value : GExpr) : QParamPPMAST :=
  .ite (guard value) (targetCell role) .nop

noncomputable def branch (cap : Capacity) (role : Role) (dim D R M : Nat)
    (value site record : GExpr) :
    CitedCallDraft.Draft (context dim D R M) (cap.sf + 1) (cap.tf + 1)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0) (sourceBody role value) (targetBody role value) :=
  CitedCallDraft.ite (guard value) (run cap role dim D R M site record)
    (skip cap dim D R M (run cap role dim D R M site record).after.next
      (run cap role dim D R M site record).records.base)

#verify_clean modularAddition
#verify_clean comparisonTail
#verify_clean run
#verify_clean skip
#verify_clean branch

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedFamily
