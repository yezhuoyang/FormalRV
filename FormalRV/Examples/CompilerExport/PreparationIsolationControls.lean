import FormalRV.Compile.Register.Cursor.CursorPreparationIsolation
import FormalRV.Examples.CompilerExport.InventoryLayoutControls

/-! Two active logical indices in the same high-rate block are distinct, but resetting one
resource block still destroys the other index. Isolation must concern whole blocks. -/
namespace FormalRV.CompilerArtifactTests.PreparationIsolationControls

open FormalRV.Compile

def code : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { name := "IdentityTwo", n := 2, k := 2, d := 1, stabs := [],
    logX := [⟨false, [(0, .x)]⟩, ⟨false, [(1, .x)]⟩],
    logZ := [⟨false, [(0, .z)]⟩, ⟨false, [(1, .z)]⟩] }

theorem code_checked : CodeInterpretation.checkCode code = true := by decide +kernel
def inventory : List TranslationValidation.GroundFactor :=
  [("LogicalAncilla", 7, 0, .x), ("LogicalAncilla", 8, 0, .x)]
def before : PreparationExecution.Ports :=
  { next := 7, addressing.ancilla := fun i ↦
      if i = 0 then some ("LogicalAncilla", 8, 0)
      else if i = 1 then some ("LogicalAncilla", 7, 1) else none }

theorem before_distinct :
    (CursorLogicalLayout.generate code 0 2 inventory before).isOk = true := by decide +kernel

theorem after_distinct :
    (CursorLogicalLayout.generate code 0 2 inventory (before.bind .tState 0)).isOk = true := by
  decide +kernel

theorem whole_block_collision_refused :
    CursorPreparationIsolation.check code 0 2 before .tState 0 = false := by decide +kernel

theorem isolation_ignores_replaced_ports :
    CursorPreparationIsolation.check code 0 3 before .cczState 0 = true := by decide +kernel

theorem fresh_whole_block_accepted :
    CursorPreparationIsolation.check code 0 2 { before with next := 9 } .tState 0 = true := by
  decide +kernel

#verify_clean code_checked
#verify_clean before_distinct
#verify_clean after_distinct
#verify_clean whole_block_collision_refused
#verify_clean isolation_ignores_replaced_ports
#verify_clean fresh_whole_block_accepted

end FormalRV.CompilerArtifactTests.PreparationIsolationControls
