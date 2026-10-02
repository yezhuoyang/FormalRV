import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryParts
import FormalRV.QParamSpecPPM.CertifiedControlledDrop

/-! Pins the retained printed QFT body while protecting the caller's scalar variables. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryParts
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

def bindings : List (String × GExpr) := [("n", .var "m"), ("base", .lit 0)]

def originalH : QParamPPMAST := match gadget.body with
  | .app (.forRange _ _ _ (.app _ h)) _ => h
  | _ => .nop

def originalSwap : QParamPPMAST := match gadget.body with
  | .app _ (.forRange _ _ _ sw) => sw
  | _ => .nop

theorem original_shape : gadget.body = .app
    (.forRange "i" (.lit 0) (.var "n")
      (.app (.forRange "s" (.lit 0) (.var "i") CertifiedControlledDrop.target) originalH))
    (.forRange "i" (.lit 0) (.div (.var "n") (.lit 2)) originalSwap) := by
  qppm_kernel_rfl

theorem binder_i (body : QParamPPMAST) (avoid : List String) (h : "i" ∉ avoid) :
    QParamPPMAST.underBinder bindings "i" body avoid = ("i", bindings) := by
  simp [QParamPPMAST.underBinder, bindings, FormalRV.Symbolic.NExpr.freeVars, h]

theorem binder_s (body : QParamPPMAST) (avoid : List String) (h : "s" ∉ avoid) :
    QParamPPMAST.underBinder bindings "s" body avoid = ("s", bindings) := by
  simp [QParamPPMAST.underBinder, bindings, FormalRV.Symbolic.NExpr.freeVars, h]

theorem target_pin (site : GExpr)
    (hi : "i" ∉ site.freeVars []) (hs : "s" ∉ site.freeVars []) :
    ScopedCallBoundary.targetBody gadget args site = targetBody := by
  have hp : gadget.params.zip args = bindings := by qppm_kernel_rfl
  unfold ScopedCallBoundary.targetBody
  rw [original_shape, hp]
  have hm : MapExpr.idM.freeVars [] = [] := by qppm_kernel_rfl
  rw [hm, List.append_nil]
  simp only [QParamPPMAST.substEWithAvoid, binder_i _ _ hi, binder_s _ _ hs]
  change _ = targetBody
  qppm_kernel_rfl

def rung : Circ := .ctrl (.add (.lit 0) (.var "s"))
  (.Rz (.add (.lit 0) (.var "i")) (.sub (.var "i") (.var "s")))

def swapArgs : List GExpr := [.add (.lit 0) (.var "i"),
  .sub (.sub (.add (.lit 0) (.var "m")) (.lit 1)) (.var "i")]

def sourceBody : Circ := .seq
  (.forRange "i" (.lit 0) (.var "m")
    (.seq (.forRange "s" (.lit 0) (.var "i") rung) hSource))
  (.forRange "i" (.lit 0) (.div (.var "m") (.lit 2))
    (.call "swapW" swapArgs MapExpr.idM))

theorem source_pin : sourceBody = ScopedCallBoundary.sourceBody ShorQftClosure.gadget args := by
  qppm_kernel_rfl

theorem target_shape : targetBody = .app
    (.forRange "i" (.lit 0) (.var "m")
      (.app (.forRange "s" (.lit 0) (.var "i") CertifiedControlledDrop.target) hTarget))
    (.forRange "i" (.lit 0) (.div (.var "m") (.lit 2))
      (.call "swapW" swapArgs MapExpr.idM)) := by
  qppm_kernel_rfl

#verify_clean original_shape
#verify_clean binder_i
#verify_clean binder_s
#verify_clean target_pin
#verify_clean source_pin
#verify_clean target_shape
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorQftEntryParts
