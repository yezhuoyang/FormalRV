import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalFile
import FormalRV.Examples.CompilerExport.ConstructedGuard
import FormalRV.Examples.CompilerExport.GuardCompositionFixtures

/-! Compile the complete parsed nested-guard example with constructed intermediate contexts.
The generated file has its own declarations, capacities, scope and exact syntax receipt. -/
namespace FormalRV.CompilerExportTests.HierarchicalFile

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation HierarchicalLowering
open FormalRV.CompilerExportTests.GuardComposition.Nested (source target)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def cfg : LocalLowering.Config := { code := target.codes[0] }
def body := source.progBody.getD .nop
def result := (lower cfg {} body).toOption.getD ⟨{}, .local ⟨{}, []⟩⟩

theorem lowered : lower cfg {} body = .ok result := rfl

theorem header : LocalLowering.InputHeader cfg source {} := by
  refine ⟨by decide +kernel, rfl, ?_, by decide, by decide, by decide, ?_, rfl, rfl⟩
  · intro name member; cases member
  · change ValidationTraversal.codeSelectionMatches "surface" 1 cfg.code = true
    decide +kernel

theorem entry : LocalLowering.Invariant cfg {} (CheckedExecution.sourceContext {}) {}
    (DynamicFileStructure.initialCursor {}) := ConstructedGuard.entry

instance (op : LocalLowering.Op) : Decidable (LocalLowering.OperandConditions cfg {} op) :=
  by cases op <;> dsimp [LocalLowering.OperandConditions, LocalLowering.LocalConditions]
     all_goals infer_instance

theorem operands : ∀ item ∈ result.output.items,
    LocalLowering.OperandConditions cfg {} item.op := by
  have checked : result.output.items.all
      (fun item ↦ decide (LocalLowering.OperandConditions cfg {} item.op)) = true :=
    by decide +kernel
  exact fun item member ↦ of_decide_eq_true (List.all_eq_true.mp checked item member)

theorem data_within : LocalLowering.DataWithin 0 (CheckedExecution.sourceContext {}) body := by
  intro factor member isData
  simp [LocalLowering.operands, body, source] at member
  rcases member with rfl | rfl <;> cases isData

def generated := result.file cfg source (.lit 0)

noncomputable def constructed (fuel : Nat) : FileReceipt cfg {} source (.lit 0) result fuel :=
  file_correct cfg {} source body (.lit 0) result fuel header rfl rfl rfl lowered entry
    operands data_within rfl rfl rfl

theorem emitted_expands (fuel : Nat) :
    GuardedTargetExecution.expand [] result.output.budget fuel
      (LocalLowering.targetContext cfg {}) generated.body.spine =
        .ok (result.output.tree cfg {}) := result.output.expands cfg {} [] fuel

theorem actual_bands : (GuardedTargetExecution.expand target.gadgets 32 8
    (CheckedExecution.targetContext {}) target.body.spine).map
      (fun tree ↦ DynamicFileScope.collect (GuardedTargetExecution.atoms tree)) =
        .ok (DynamicFileScope.collect
          (GuardedTargetExecution.atoms (result.output.tree cfg {}))) := rfl

def guardShape : GuardedTargetExecution.Action → GuardedTargetExecution.Action
  | .skip | .atom _ => .skip
  | .seq first second => .seq (guardShape first) (guardShape second)
  | .guard selectors body => .guard selectors (guardShape body)

theorem actual_guard_shape : (GuardedTargetExecution.expand target.gadgets 32 8
    (CheckedExecution.targetContext {}) target.body.spine).map guardShape =
      .ok (guardShape (result.output.tree cfg {})) := rfl

theorem capacities : ({} : Environment).eval (generated.progAnc.getD (.lit 0)) = 6 ∧
    ({} : Environment).eval (generated.progC.getD (.lit 0)) = 4 ∧
    ({} : Environment).eval result.after.bindings.next = 2 := by decide +kernel

theorem uncertain_port_refused :
    SymbolicPorts.resolve (.lit 0) result.after.bindings.ports = .error () := rfl

theorem selectors_preserved :
    (SymbolicRecordLookup.resolve .c (.lit 0) result.after.bindings.records).map
      (Option.map (fun band ↦ band.at {})) = .ok (some (0, 2)) ∧
    (SymbolicRecordLookup.resolve .c (.lit 1) result.after.bindings.records).map
      (Option.map (fun band ↦ band.at {})) = .ok (some (2, 4)) := ⟨rfl, rfl⟩

#verify_clean lowered
#verify_clean header
#verify_clean entry
#verify_clean operands
#verify_clean data_within
#verify_clean constructed
#verify_clean emitted_expands
#verify_clean actual_bands
#verify_clean actual_guard_shape
#verify_clean capacities
#verify_clean uncertain_port_refused
#verify_clean selectors_preserved

end FormalRV.CompilerExportTests.HierarchicalFile
