import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantLoopFamily

/-! Actual constant-preparation calls with explicit binder hygiene at caller entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantFamily

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open ShorLocalCallees (context)

def args (value : GExpr) : List GExpr :=
  [.var "bits", .var "base", value, .var "__cw", .var "__anc"]

def bindings (value : GExpr) : List (String × GExpr) :=
  (ShorControlledPrep.gadget .constant).params.zip (args value)

def sourceLoop (value : GExpr) : Circ :=
  .forRange "b" (.lit 0) (.var "bits") (sourceBody value)

def targetLoop (value : GExpr) : QParamPPMAST :=
  .forRange "b" (.lit 0) (.var "bits") (targetBody value)

theorem source_pin (value : GExpr) :
    sourceLoop value =
      ScopedCallBoundary.sourceBody (ShorControlledPrep.gadget .constant) (args value) := by
  qppm_kernel_rfl

theorem target_shape :
    (ShorControlledPrep.targetGadget .constant).body = targetLoop (.var "cst") := by
  qppm_kernel_rfl

theorem cell_substitution (value : GExpr) (avoid : List String) :
    targetCell.substEWithAvoid avoid (bindings value) = targetCell := by
  qppm_kernel_rfl

theorem binder_pin (value site : GExpr)
    (hvalue : (value.freeVars []).contains "b" = false)
    (hsite : (site.freeVars []).contains "b" = false) :
    QParamPPMAST.underBinder (bindings value) "b" (targetBody (.var "cst"))
      (site.freeVars []) = ("b", bindings value) := by
  have hv : "b" ∉ value.freeVars [] := by simpa using hvalue
  have hs : "b" ∉ site.freeVars [] := by simpa using hsite
  simp [QParamPPMAST.underBinder, bindings, args, ShorControlledPrep.gadget,
      FormalRV.Symbolic.NExpr.freeVars, hv, hs]

theorem target_pin (value site : GExpr)
    (hvalue : (value.freeVars []).contains "b" = false)
    (hsite : (site.freeVars []).contains "b" = false) :
    targetLoop value =
      ScopedCallBoundary.targetBody (ShorControlledPrep.targetGadget .constant)
        (args value) site := by
  unfold ScopedCallBoundary.targetBody
  rw [target_shape]
  have hm : MapExpr.idM.freeVars [] = [] := by qppm_kernel_rfl
  have hp : (ShorControlledPrep.targetGadget .constant).params.zip (args value) =
      bindings value := by qppm_kernel_rfl
  rw [hm, List.append_nil, hp]
  change targetLoop value =
    (targetLoop (.var "cst")).substEWithAvoid (site.freeVars []) (bindings value)
  unfold targetLoop
  rw [QParamPPMAST.substEWithAvoid, binder_pin value site hvalue hsite]
  simp only [targetBody, QParamPPMAST.substEWithAvoid, cell_substitution]
  qppm_kernel_rfl

noncomputable def called (cap : Capacity) (dim D R M : Nat)
    (value site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 3) = true)
    (hvalue : (value.freeVars []).contains "b" = false)
    (hsite : (site.freeVars []).contains "b" = false) :
    CitedCallDraft.Draft (context dim D R M) (cap.sf + 3) (cap.tf + 3)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0)
      (.call "!ctl!prepConst" (args value) MapExpr.idM)
      (.call "!ctl!prepConst" (args value) MapExpr.idM) :=
  CitedCallDraft.callWithBodies (ShorControlledPrep.source_lookup .constant)
    (ShorControlledPrep.target_lookup .constant)
    (loop cap dim D R M (.var "bits") value site record hygiene)
    (source_pin value) (target_pin value site hvalue hsite)

#verify_clean source_pin
#verify_clean target_shape
#verify_clean cell_substitution
#verify_clean binder_pin
#verify_clean target_pin
#verify_clean called

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorConstantFamily
