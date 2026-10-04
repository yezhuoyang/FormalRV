import FormalRV.Compile.NativeResourceRegions
import FormalRV.Examples.ResourceComposition.Nested
import FormalRV.Examples.ResourceComposition.Loop
import FormalRV.Examples.ResourceComposition.Table
import FormalRV.Examples.ResourceComposition.Guarded
import FormalRV.Examples.ControlScope.Rotation

/-! Automatic resource contracts for actual emitted regions. The generator receives only
native plans, the selected code, and emitted syntax; no example-specific allocation proof
or parameter sample is supplied. -/
namespace FormalRV.Examples.ResourceComposition.GeneratedRegions
open FormalRV.Compile NativeResourceRegions NativeLoweringPlan NativePlanReservations
open FormalRV.QParamQEC.Syntax TranslationValidation
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def nestedRoot : Plan := Nested.plans[0].2
def loopRoot : Plan := Loop.plans[0].2
def tableRoot : Plan := Table.plans[0].2
def guardedRoot : Plan := Guarded.plans[0].2
def branchRoot : Plan := ControlScope.Rotation.plans[0].2

def replacePitch (root : Plan) (pitch : Resources) : Plan := match root with
  | .node s children => .node { s with loopPitch := some pitch } children

theorem zero_pitch_rejected :
    (generate Table.target.codes[0] Table.target.mergedDecls
      (replacePitch tableRoot zero) zero Table.target.body.spine).isSome = false := by
  decide +kernel

def finalTableEntryPitch : Resources :=
  ⟨.lit 0, .arr "synthAnc" (.sub (.var "n") (.lit 1)), .lit 0,
    .arr "synthBits" (.sub (.var "n") (.lit 1))⟩

theorem final_table_entry_rejected :
    (generate Table.target.codes[0] Table.target.mergedDecls
      (replacePitch tableRoot finalTableEntryPitch) zero Table.target.body.spine).isSome = false := by
  decide +kernel

theorem missing_body_rejected :
    (generate Nested.target.codes[0] Nested.target.mergedDecls
      nestedRoot zero []).isSome = false := by decide +kernel

theorem duplicate_body_rejected :
    (generate Nested.target.codes[0] Nested.target.mergedDecls nestedRoot zero
      (Nested.target.body.spine ++ Nested.target.body.spine)).isSome = false := by decide +kernel

def doubledBranch : List Prog := match ControlScope.Rotation.target.body.spine with
  | .forRange v lo _ body :: rest => .forRange v lo (.lit 2) body :: rest
  | other => other

theorem repeated_branch_rejected :
    (generate ControlScope.Rotation.target.codes[0] ControlScope.Rotation.target.mergedDecls
      branchRoot zero doubledBranch).isSome = false := by decide +kernel

def capturedOffset : Resources := ⟨.lit 0, .var "i", .lit 0, .lit 0⟩

theorem captured_loop_base_rejected :
    (generate Table.target.codes[0] Table.target.mergedDecls tableRoot capturedOffset
      (ProgramRelocation.program (offsets capturedOffset) 0 Table.target.body).spine).isSome =
      false := by decide +kernel

theorem file_capacities_generated :
    (file Nested.source Nested.target Nested.target.codes[0] nestedRoot).isSome = true ∧
    (file Loop.source Loop.target Loop.target.codes[0] loopRoot).isSome = true ∧
    (file Table.source Table.target Table.target.codes[0] tableRoot).isSome = true ∧
    (file Guarded.source Guarded.target Guarded.target.codes[0] guardedRoot).isSome = true ∧
    (file ControlScope.Rotation.source ControlScope.Rotation.target
      ControlScope.Rotation.target.codes[0] branchRoot).isSome = true := by decide +kernel

theorem undersized_header_rejected :
    (file Table.source { Table.target with progAnc := some (.lit 0) }
      Table.target.codes[0] tableRoot).isSome = false := by decide +kernel

theorem wrong_physical_code_rejected :
    (file Table.source Table.target { Table.target.codes[0] with n := 0 }
      tableRoot).isSome = false := by decide +kernel

#verify_clean zero_pitch_rejected
#verify_clean final_table_entry_rejected
#verify_clean missing_body_rejected
#verify_clean duplicate_body_rejected
#verify_clean repeated_branch_rejected
#verify_clean captured_loop_base_rejected
#verify_clean file_capacities_generated
#verify_clean undersized_header_rejected
#verify_clean wrong_physical_code_rejected
end FormalRV.Examples.ResourceComposition.GeneratedRegions
