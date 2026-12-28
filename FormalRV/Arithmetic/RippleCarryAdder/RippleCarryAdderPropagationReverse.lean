import FormalRV.Arithmetic.RippleCarryAdder.PropagationReverse.SemanticCorrectness
import FormalRV.Arithmetic.RippleCarryAdder.PropagationReverse.ApplyNatBridge
import FormalRV.Arithmetic.RippleCarryAdder.PropagationReverse.PatchedCarryLemmas
import FormalRV.Arithmetic.RippleCarryAdder.PropagationReverse.CarryClearanceBackbone

/-!
# Reverse-cascade correctness and carry clearance of the Gidney adder

This module re-exports the `PropagationReverse/` submodules: `SemanticCorrectness` (the headline
`gidney_classical_action_with_reverse`), `ApplyNatBridge` (the `Gate.applyNat` form of the adder),
`PatchedCarryLemmas` (per-step carry clearance of the patched reverse) and `CarryClearanceBackbone`
(`gidney_adder_full_faithful_no_measurement_patched_clears_carries`). It keeps this import path for
the PPM, correctness and package modules that import it.
-/
