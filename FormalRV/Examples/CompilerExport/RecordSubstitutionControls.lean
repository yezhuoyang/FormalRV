import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordSelector

/-! Regression controls for substituted families: pre-binder bounds and allocation pitch,
body shadowing, simultaneous replacement precedence, capture refusal and guarded barriers. -/
namespace FormalRV.CompilerExportTests.RecordSubstitutionControls

open FormalRV.Compile
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def family : RecordFamilies.Family :=
  ⟨"j", .var "i", .add (.var "i") (.lit 3), .lit 5, .var "i",
    [⟨.c, .var "j", ⟨.var "j", .add (.var "j") (.lit 1)⟩, true⟩]⟩

def selected (args : List (String × IdxExpr)) (f : RecordFamilies.Family) :=
  ((RecursiveRecordSelector.resolve [] .c (.lit 3) args (.leaf (.loop f))).toOption.bind
    (fun receipt ↦ receipt.1)).map (fun band ↦ band.at ({} : Environment))

theorem substituted_family : selected [("i", .lit 2)] family = some (10, 11) := by
  decide +kernel

theorem shadowed_body :
    selected [("j", .lit 99), ("i", .lit 2)] family = some (10, 11) := by decide +kernel

theorem first_binding_wins :
    selected [("i", .lit 2), ("i", .lit 20)] family = some (10, 11) := by decide +kernel

def selfBound : RecordFamilies.Family :=
  { family with
    lower := .var "j", upper := .add (.var "j") (.lit 3),
    pitch := .var "j", base := .var "j" }

theorem bounds_before_binding : selected [("j", .lit 2)] selfBound = some (7, 8) := by
  decide +kernel

theorem capturing_replacement_refused :
    selected [("i", .var "j")] family = none := by decide +kernel

theorem capture_under_table_refused :
    CallBinderSubstitution.free "j" [("i", .tableMax "synthesis" (.var "j"))] = false := by
  decide +kernel

theorem harmless_shadowed_capture :
    CallBinderSubstitution.free "j" [("j", .var "j"), ("i", .lit 2)] = true := by
  decide +kernel

theorem uncertain_family_refused :
    selected [("i", .lit 2)] { family with body := family.body.map GuardExports.record } =
      none := by decide +kernel

theorem restored_zero :
    SymbolicSelectorRange.leq (.lit 0) (.add (.sub (.lit 0) (.lit 1)) (.lit 1)) = true := by
  decide +kernel

theorem insufficient_restoration_refused :
    SymbolicSelectorRange.leq (.var "n") (.add (.sub (.var "n") (.lit 2)) (.lit 1)) =
      false := by decide +kernel

theorem restoration_counterexample :
    ¬ (2 : Nat) ≤ 2 - 2 + 1 := by omega

#verify_clean substituted_family
#verify_clean shadowed_body
#verify_clean first_binding_wins
#verify_clean bounds_before_binding
#verify_clean capturing_replacement_refused
#verify_clean capture_under_table_refused
#verify_clean harmless_shadowed_capture
#verify_clean uncertain_family_refused
#verify_clean restored_zero
#verify_clean insufficient_restoration_refused
#verify_clean restoration_counterexample

end FormalRV.CompilerExportTests.RecordSubstitutionControls
