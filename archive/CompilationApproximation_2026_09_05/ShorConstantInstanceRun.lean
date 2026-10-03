import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstanceSyntax

/-! Controlled constant-preparation cells at explicit caller allocation entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.CitedCallSemantics FormalRV.QParamSpecPPM.ContextualAllocation
open ShorLocalCallees (context)

/-- Capacity witnesses concern syntax only; physical admission remains generated. -/
structure Capacity where
  sf : Nat
  tf : Nat
  cmap : CMap := []
  runScope : ∀ op site,
    inlineAt ShorCompileStages.resolvedGs tf site [] (targetCell op) =
      some (scopedCell op site)
  skipScope : ∀ site,
    inlineAt ShorCompileStages.resolvedGs tf site [] .nop = some (.nop, site, [])

def standard (sf : Nat) (cmap : CMap) : Capacity where
  sf := sf
  tf := 133
  cmap := cmap
  runScope := by intro op site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

def comparisonPrefix (cmap : CMap) : Capacity where
  sf := 22
  tf := 132
  cmap := cmap
  runScope := by intro op site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

def comparisonTail (cmap : CMap) : Capacity where
  sf := 19
  tf := 130
  cmap := cmap
  runScope := by intro op site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

noncomputable def run (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) :
    CitedCallDraft.Draft (context dim D R M) cap.sf cap.tf
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off (cell op) (targetCell op) :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.runAt (context dim D R M) cap.sf cap.tf ⟨site, []⟩
      ⟨(scopedCell op site).2.1, (scopedCell op site).2.2⟩ ⟨record, cap.cmap⟩
      off site (cell op) (targetCell op)
      (by qppm_kernel_rfl) (by
        change inlineAt ShorCompileStages.resolvedGs cap.tf site [] (targetCell op) = _
        rw [cap.runScope]
        change some (scopedCell op site) =
          some (ScopedCheckedRun.target site (cell op),
            (scopedCell op site).2.1, (scopedCell op site).2.2)
        rw [cell_shape]))

noncomputable def skip (cap : Capacity) (dim D R M : Nat) (off site record : GExpr) :
    CitedCallDraft.Draft (context dim D R M) cap.sf cap.tf
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off .skip .nop :=
  CitedCallDraft.ofBackward
    (CitedBackwardDraft.runAt (context dim D R M) cap.sf cap.tf ⟨site, []⟩
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off site .skip .nop rfl (by
        change inlineAt ShorCompileStages.resolvedGs cap.tf site [] .nop = _
        rw [cap.skipScope]
        qppm_kernel_rfl))

noncomputable def branch (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) :
    CitedCallDraft.Draft (context dim D R M) (cap.sf + 1) (cap.tf + 1)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ off (sourceBody op) (targetBody op) :=
  CitedCallDraft.ite (guard op) (run cap op dim D R M off site record)
    (skip cap dim D R M off (run cap op dim D R M off site record).after.next
      (run cap op dim D R M off site record).records.base)

#verify_clean standard
#verify_clean comparisonPrefix
#verify_clean comparisonTail
#verify_clean run
#verify_clean skip
#verify_clean branch

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantInstance
