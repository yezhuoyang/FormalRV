import FormalRV.Examples.OperandFamilies.Frame70
import FormalRV.Examples.OperandFamilies.Frame190
import FormalRV.Compile.Admission.QecScalarScope

namespace FormalRV.Examples.OperandFamilies.Controls
open FormalRV.Compile FormalRV.QParamQEC.Syntax
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def factor (family : String) : LFactor := ⟨family, .lit 0, .lit 0, .z, 0⟩
def bad : Prog := .stmt (.frame [factor "LogicDat"])
def badFile : File := {Frame70.source with body := bad}

theorem old_call_check_misses_operand :
    QecFamilyScope.check Frame70.code.name badFile = true := by decide +kernel

theorem scalar_check_misses_operand : QecScalarScope.checkFile badFile = true := by
  decide +kernel

theorem wrong_operand_refused : QecOperandFamilies.checkFile badFile = false := by decide +kernel

theorem old_dispatch_aliases : QecOperandFamilies.loweredRole "LogicDat" = .data := rfl

theorem resolver_refuses : QecOperandFamilies.resolve "LogicData" "LogicDat" = none := rfl

theorem hidden_loop_refused (lo hi : FormalRV.QEC.Parametric.IdxExpr) :
    QecOperandFamilies.checkBody "LogicData" (.forRange "i" lo hi bad) = false := rfl

theorem hidden_guard_refused (selectors : List CSel) :
    QecOperandFamilies.checkBody "LogicData" (.guard selectors bad) = false := rfl

def unused : Gadget := ⟨"unused", [], bad, Frame70.source.ftotals, []⟩

theorem unused_body_refused :
    QecOperandFamilies.checkFile {Frame70.source with gadgets := [unused]} = false := by
  decide +kernel

def aliasFormals : List Formal := [.fam Frame70.code.name (.lit 1) "Payload"]

theorem alias_admitted : QecOperandFamilies.checkFile {Frame70.source with
    progFormals := aliasFormals, body := .stmt (.frame [factor "Payload"])} = true := by
  decide +kernel

theorem alias_replaces_default : QecOperandFamilies.checkFile {Frame70.source with
    progFormals := aliasFormals} = false := by decide +kernel

theorem two_data_families_refused : QecOperandFamilies.dataName "LogicData"
    (aliasFormals ++ [.fam Frame70.code.name (.lit 1) "Other"]) = none := by decide +kernel

theorem logical_ancilla_distinct :
    QecOperandFamilies.resolve "Payload" "LogicalAncilla" = some .logicalAncilla ∧
    QecOperandFamilies.resolve "Payload" "Payload" = some .data := by decide +kernel

#verify_clean old_call_check_misses_operand
#verify_clean scalar_check_misses_operand
#verify_clean wrong_operand_refused
#verify_clean old_dispatch_aliases
#verify_clean resolver_refuses
#verify_clean hidden_loop_refused
#verify_clean hidden_guard_refused
#verify_clean unused_body_refused
#verify_clean alias_admitted
#verify_clean alias_replaces_default
#verify_clean two_data_families_refused
#verify_clean logical_ancilla_distinct
end FormalRV.Examples.OperandFamilies.Controls
