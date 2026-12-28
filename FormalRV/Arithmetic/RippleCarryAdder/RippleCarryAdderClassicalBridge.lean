import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.UnfoldAndCarry
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.SumfbTestBit
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.InputEval
import FormalRV.Arithmetic.RippleCarryAdder.ClassicalBridge.PropagationInvariantBackbone

/-!
# Classical bridge for the Gidney ripple-carry adder

This module re-exports the `ClassicalBridge/` submodules, which link the adder's basis-state
cascades to classical arithmetic: `UnfoldAndCarry` (structural unfolding of the faithful adder and
`Adder.carry` algebra), `SumfbTestBit` (`Adder.sumfb_eq_testBit_add`), `InputEval` (evaluation of
`adder_input_F`) and `PropagationInvariantBackbone` (the propagation invariant
`Gidney.propagation_step_invariant_holds`). It keeps this import path for existing importers.
-/
