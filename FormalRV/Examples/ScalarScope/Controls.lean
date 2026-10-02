import FormalRV.Examples.ScalarScope.Scope90
import FormalRV.Examples.ScalarScope.Scope170

namespace FormalRV.Examples.ScalarScope.Controls
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def erased : IdxExpr := .sub (.var "missing") (.var "missing")
def hiddenExtent : File := { Scope90.qecSource with
  gadgets := [{ Scope90.callee with
    gformals := [.fam "FiveQubit" erased "LogicData", .idx "n"] }] }

theorem extent_simplification_hides_unknown :
    QecFamilyExtent.check "FiveQubit" hiddenExtent = true := by decide +kernel
theorem original_extent_checked : QecScalarScope.checkFile hiddenExtent = false := by decide +kernel

theorem original_expression_checked : ArtifactSurface.foldIndex erased = .lit 0 ∧
    QecScalarScope.closed ["k"] erased = false := by decide +kernel

def badCall : Prog := .call "touchSized" [.var "LogicData", erased]
theorem arbitrary_loop_bounds_cannot_hide (lo hi : IdxExpr) :
    QecScalarScope.check Scope90.qecSource.gadgets ["k"] (.forRange "i" lo hi badCall) =
      false := by
  change (! ["k"].contains "i" && QecScalarScope.expressions ["k"] [lo, hi] && false) = false
  exact Bool.and_false _

theorem active_binder_cannot_be_shadowed : QecScalarScope.check Scope90.qecSource.gadgets
    ["k"] (.forRange "k" (.lit 0) (.lit 0) .skip) = false := by decide +kernel

theorem escaped_binder_refused : QecScalarScope.check Scope90.qecSource.gadgets ["k"]
    (.seq (.forRange "i" (.lit 0) (.lit 1) .skip)
      (.call "touchSized" [.var "LogicData", .var "i"])) = false := by decide +kernel

theorem family_identifier_is_not_a_scalar : QecScalarScope.check Scope90.qecSource.gadgets ["k"]
    (.call "touchSized" [.var "LogicData", .var "LogicData"]) = false := by decide +kernel

theorem declared_loop_scalar_admitted : QecScalarScope.check Scope90.qecSource.gadgets ["k"]
    (.forRange "i" (.lit 2) (.lit 4) (.call "touchSized" [.var "LogicData", .var "i"])) =
      true := by decide +kernel

theorem table_bound_scalar_checked : QecScalarScope.closed ["k"] (.tableMax "t" erased) =
    false := by decide +kernel

theorem unused_body_checked : QecScalarScope.checkFile
    { Scope90.qecSource with gadgets := Scope90.qecSource.gadgets ++
        [{ Scope90.callee with gname := "unused", gbody := badCall }] } = false := by
  decide +kernel

theorem source_actual_transport (env : TranslationValidation.Environment) :
    (QecCallProjection.sourceEnvironment env Scope90.callee.gformals
      [.var "LogicData", Scope90.actual]).eval (.var "n") = env.eval (.var "k") := by
  simp [QecCallProjection.sourceEnvironment, Scope90.callee, Scope90.qecSource, Scope90.actual,
    TranslationValidation.Environment.eval, nexpr_eval]

#verify_clean extent_simplification_hides_unknown
#verify_clean original_extent_checked
#verify_clean original_expression_checked
#verify_clean arbitrary_loop_bounds_cannot_hide
#verify_clean active_binder_cannot_be_shadowed
#verify_clean escaped_binder_refused
#verify_clean family_identifier_is_not_a_scalar
#verify_clean declared_loop_scalar_admitted
#verify_clean table_bound_scalar_checked
#verify_clean unused_body_checked
#verify_clean source_actual_transport
end FormalRV.Examples.ScalarScope.Controls
