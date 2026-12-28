import FormalRV.QParamSpec.Cost.RowAtPoint
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParam.QParamFromProg

/-!
# Measure and reset: the cost row

The `resource` line of `reset.prog` states what the program costs. `reset_cost` computes the cost of
the program that Lean reads from the file, and `reset_row` and `reset_layers` show that the line
states it, on a device of any size.
-/

set_option autoImplicit false

namespace FormalRV.Examples.MeasureReset

open FormalRV.Shor.Program.GateLang FormalRV.QParamSpec.QParamSpec.Meaning

prog_def resetCircuit from "FormalRV/Examples/MeasureReset/reset.prog"
qparmspec_def resetSpec from "FormalRV/Examples/MeasureReset/reset.prog" for "reset"
qparmspec_defs resetFunctions from "FormalRV/Examples/MeasureReset/reset.prog"

/-- The cost of `reset.prog`: one Clifford gate and one measurement. -/
def resetCost : Cost := { cliff := 1, meas := 1 }

/-- `resetCost` is the cost of the program. -/
theorem reset_cost : Circ.cost? [] [] resetCircuit = some resetCost := rfl

/-- The `resource` line states the gates of the program. -/
theorem reset_row (dim : Nat) :
    specCostOK resetSpec resetFunctions 64 (blockCtx resetSpec resetFunctions 64 dim [])
      resetCost := by
  row_at_point resetSpec resetFunctions

/-- The `resource` line states the depth of the program. -/
theorem reset_layers (dim : Nat) :
    specLayeringOK resetSpec resetFunctions 64 (blockCtx resetSpec resetFunctions 64 dim []) [] []
      resetCircuit := by
  row_at_point resetSpec resetFunctions

end FormalRV.Examples.MeasureReset
