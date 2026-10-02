import FormalRV.Examples.FamilyCalls.Frame30
import FormalRV.Examples.FamilyCalls.Frame90
import FormalRV.Examples.CallProjection.SourceLink

namespace FormalRV.Examples.FamilyCalls.Controls
open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.System.SysProg (SysOp Site)
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def family : Formal := .fam "FiveQubit" (.lit 1) "LogicData"

theorem former_projection_erases_wrong_family :
    QecCallProjection.project [family] [.var "LogicalAncilla"] = some [] := rfl

theorem safe_projection_rejects_wrong_family :
    QecFamilyScope.project [family] [.var "LogicalAncilla"] = none := rfl

theorem all_saved_call_sources_admitted :
    QecFamilyScope.check "FiveQubit" CallProjection.SourceLink.qecSource = true ∧
    QecFamilyScope.check "FiveQubit" CallProjection.SourceLink.nestedSource = true := by
  decide +kernel

theorem arbitrary_loop_bounds_do_not_hide_calls (lo hi : IdxExpr) :
    QecFamilyScope.checkCalls (QecFamilyScope.call [family] Frame30.qecSource.gadgets)
      (.forRange "i" lo hi (.call "touch" [.var "LogicalAncilla"])) = false := rfl

theorem undeclared_caller_refused : QecFamilyScope.check "FiveQubit"
    { Frame30.qecSource with progFormals := [] } = false := by decide +kernel

theorem wrong_code_refused : QecFamilyScope.check "Steane" Frame30.qecSource = false := by
  decide +kernel

theorem unused_gadget_checked : QecFamilyScope.check "FiveQubit"
    { Frame30.qecSource with gadgets := Frame30.qecSource.gadgets ++
        [{ Frame30.callee with gname := "unused", gbody := .call "missing" [] }] } = false := by
  decide +kernel

def wrongAxis := Frame30.raw.map (fun op : SysOp ↦
  { op with qubits := op.qubits.map (fun site : Site ↦ { site with pauli := some 0 }) })

theorem wrong_axis_refused : (DirectFrame.certify Frame30.code Frame30.program.env
    Frame30.callee.gbody wrongAxis).isNone = true := by decide +kernel

theorem no_extra_or_missing_operations :
    (DirectFrame.certify Frame30.code Frame30.program.env Frame30.callee.gbody []).isNone = true ∧
    (DirectFrame.certify Frame30.code Frame30.program.env Frame30.callee.gbody
      (Frame30.raw ++ Frame30.raw)).isNone = true := by decide +kernel

theorem arbitrary_nested_gadget_calls {name : String} {args : List IdxExpr} {g : Gadget}
    (member : g ∈ CallProjection.SourceLink.nestedSource.gadgets)
    (occurrence : QecFamilyScope.Occurs name args g.gbody) :
    QecFamilyScope.call g.gformals CallProjection.SourceLink.nestedSource.gadgets name args =
      true :=
  QecFamilyScope.checked_gadget all_saved_call_sources_admitted.2 member occurrence

#verify_clean former_projection_erases_wrong_family
#verify_clean safe_projection_rejects_wrong_family
#verify_clean all_saved_call_sources_admitted
#verify_clean arbitrary_loop_bounds_do_not_hide_calls
#verify_clean undeclared_caller_refused
#verify_clean wrong_code_refused
#verify_clean unused_gadget_checked
#verify_clean wrong_axis_refused
#verify_clean no_extra_or_missing_operations
#verify_clean arbitrary_nested_gadget_calls
end FormalRV.Examples.FamilyCalls.Controls
