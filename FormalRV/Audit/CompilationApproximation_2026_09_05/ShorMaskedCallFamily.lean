import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedLoopFamily

/-! Actual masked-preparation calls with explicit binder hygiene at caller entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedFamily

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open ShorLocalCallees (context)

def args (role : Role) (value : GExpr) : List GExpr :=
  [.var "bits", .var "base", value, wire role, .var "__cw", .var "__anc"]

def bindings (role : Role) (value : GExpr) : List (String × GExpr) :=
  (ShorControlledPrep.gadget .masked).params.zip (args role value)

def sourceLoop (role : Role) (value : GExpr) : Circ :=
  .forRange "b" (.lit 0) (.var "bits") (sourceBody role value)

def targetLoop (role : Role) (value : GExpr) : QParamPPMAST :=
  .forRange "b" (.lit 0) (.var "bits") (targetBody role value)

theorem source_pin (role : Role) (value : GExpr) :
    sourceLoop role value =
      ScopedCallBoundary.sourceBody (ShorControlledPrep.gadget .masked) (args role value) := by
  cases role <;> qppm_kernel_rfl

theorem target_shape :
    (ShorControlledPrep.targetGadget .masked).body = targetLoop .flag (.var "cst") := by
  qppm_kernel_rfl

theorem cell_substitution (role : Role) (value : GExpr) (avoid : List String) :
    (targetCell .flag).substEWithAvoid avoid (bindings role value) = targetCell role := by
  cases role <;> qppm_kernel_rfl

theorem binder_pin (role : Role) (value site : GExpr)
    (hvalue : (value.freeVars []).contains "b" = false)
    (hsite : (site.freeVars []).contains "b" = false) :
    QParamPPMAST.underBinder (bindings role value) "b" (targetBody .flag (.var "cst"))
      (site.freeVars []) = ("b", bindings role value) := by
  have hv : "b" ∉ value.freeVars [] := by simpa using hvalue
  have hs : "b" ∉ site.freeVars [] := by simpa using hsite
  cases role <;>
    simp [QParamPPMAST.underBinder, bindings, args, wire, ShorControlledPrep.gadget,
      FormalRV.Symbolic.NExpr.freeVars, hv, hs]

theorem target_pin (role : Role) (value site : GExpr)
    (hvalue : (value.freeVars []).contains "b" = false)
    (hsite : (site.freeVars []).contains "b" = false) :
    targetLoop role value =
      ScopedCallBoundary.targetBody (ShorControlledPrep.targetGadget .masked)
        (args role value) site := by
  unfold ScopedCallBoundary.targetBody
  rw [target_shape]
  have hm : MapExpr.idM.freeVars [] = [] := by qppm_kernel_rfl
  have hp : (ShorControlledPrep.targetGadget .masked).params.zip (args role value) =
      bindings role value := by qppm_kernel_rfl
  rw [hm, List.append_nil, hp]
  change targetLoop role value =
    (targetLoop .flag (.var "cst")).substEWithAvoid (site.freeVars []) (bindings role value)
  unfold targetLoop
  rw [QParamPPMAST.substEWithAvoid, binder_pin role value site hvalue hsite]
  simp only [targetBody, QParamPPMAST.substEWithAvoid, cell_substitution]
  cases role <;> qppm_kernel_rfl

noncomputable def called (cap : Capacity) (role : Role) (dim D R M : Nat)
    (value site record : GExpr)
    (hygiene : loopLayoutOK "b" (.lit 0) site (.lit 21) = true)
    (hvalue : (value.freeVars []).contains "b" = false)
    (hsite : (site.freeVars []).contains "b" = false) :
    CitedCallDraft.Draft (context dim D R M) (cap.sf + 3) (cap.tf + 3)
      ⟨site, []⟩ ⟨record, cap.cmap⟩ (.lit 0)
      (.call "!ctl!prepMasked" (args role value) MapExpr.idM)
      (.call "!ctl!prepMasked" (args role value) MapExpr.idM) :=
  CitedCallDraft.callWithBodies (ShorControlledPrep.source_lookup .masked)
    (ShorControlledPrep.target_lookup .masked)
    (loop cap role dim D R M (.var "bits") value site record hygiene)
    (source_pin role value) (target_pin role value site hvalue hsite)

#verify_clean source_pin
#verify_clean target_shape
#verify_clean cell_substitution
#verify_clean binder_pin
#verify_clean target_pin
#verify_clean called

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedFamily
