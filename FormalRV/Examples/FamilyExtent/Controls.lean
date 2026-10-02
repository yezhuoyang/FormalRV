import FormalRV.Examples.FamilyExtent.Extent80
import FormalRV.Examples.FamilyExtent.Extent140
import FormalRV.Examples.CallProjection.SourceLink

namespace FormalRV.Examples.FamilyExtent.Controls
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def undersized : File := { Extent80.qecSource with
  progFormals := [.fam "FiveQubit" (.lit 1) "LogicData"] }

theorem old_check_misses_extent : QecFamilyScope.check "FiveQubit" undersized = true := by
  decide +kernel
theorem incompatible_extent_refused : QecFamilyExtent.check "FiveQubit" undersized = false := by
  decide +kernel

theorem arbitrary_loop_bounds_cannot_hide (lo hi : IdxExpr) :
    QecFamilyScope.checkCalls (QecFamilyExtent.call undersized.progFormals undersized.gadgets)
      (.forRange "i" lo hi undersized.body) = false := by
  change QecFamilyExtent.call undersized.progFormals undersized.gadgets
    "touchSized" [.var "LogicData", .lit 2] = false
  decide +kernel

def symbolic : File := { Extent80.qecSource with
  params := ["k"], progFormals := [.fam "FiveQubit" (.var "k") "LogicData"],
  body := .call "touchSized" [.var "LogicData", .var "k"] }

theorem symbolic_admitted : QecFamilyExtent.check "FiveQubit" symbolic = true := by decide +kernel

theorem symbolic_scope_transport (env : TranslationValidation.Environment) :
    (QecCallProjection.sourceEnvironment env Extent80.callee.gformals
      [.var "LogicData", .var "k"]).eval (.var "n") = env.eval (.var "k") := by
  simp [QecCallProjection.sourceEnvironment, Extent80.callee, Extent80.qecSource,
    TranslationValidation.Environment.eval, nexpr_eval]

theorem one_witness_does_not_admit_unbounded_family : QecFamilyExtent.check "FiveQubit"
    { symbolic with progFormals := [.fam "FiveQubit" (.lit 1) "LogicData"] } = false := by
  decide +kernel

theorem unused_gadget_cannot_hide : QecFamilyExtent.check "FiveQubit"
    { Extent80.qecSource with gadgets := Extent80.qecSource.gadgets ++
      [{ Extent80.callee with
          gname := "unused"
          gformals := undersized.progFormals
          gbody := undersized.body }] } = false := by decide +kernel

theorem wrong_scalar_binding_refused : (DirectFrame.certify Extent80.code
    (fun name ↦ (QecCallProjection.sourceEnvironment {} Extent80.callee.gformals
      [.var "LogicData", .lit 3]).eval (.var name))
    Extent80.callee.gbody Extent80.raw).isNone = true := by decide +kernel

theorem previous_allocation_sources_still_admitted :
    QecFamilyExtent.check "FiveQubit" CallProjection.SourceLink.qecSource = true ∧
    QecFamilyExtent.check "FiveQubit" CallProjection.SourceLink.nestedSource = true := by
  decide +kernel

#verify_clean old_check_misses_extent
#verify_clean incompatible_extent_refused
#verify_clean arbitrary_loop_bounds_cannot_hide
#verify_clean symbolic_admitted
#verify_clean symbolic_scope_transport
#verify_clean one_witness_does_not_admit_unbounded_family
#verify_clean unused_gadget_cannot_hide
#verify_clean wrong_scalar_binding_refused
#verify_clean previous_allocation_sources_still_admitted
end FormalRV.Examples.FamilyExtent.Controls
