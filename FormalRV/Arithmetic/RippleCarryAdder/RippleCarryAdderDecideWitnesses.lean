import FormalRV.Arithmetic.RippleCarryAdder.DecideWitnesses.ForwardInvariant
import FormalRV.Arithmetic.RippleCarryAdder.DecideWitnesses.FinalCXLayer
import FormalRV.Arithmetic.RippleCarryAdder.DecideWitnesses.ReverseStepScaffold
import FormalRV.Arithmetic.RippleCarryAdder.DecideWitnesses.ReverseFramesAndHeadline

/-!
# Forward and reverse cascade invariants of the Gidney adder

This module re-exports the `DecideWitnesses/` submodules: `ForwardInvariant` (the post-forward invariant
`Gidney.post_last_bit_invariant_holds` with `decide` witnesses), `FinalCXLayer` (the final-CX layer and the
first reverse-step lemmas), `ReverseStepScaffold` (the step-indexed reverse invariant) and
`ReverseFramesAndHeadline` (reverse-cascade frames and the sum-bit cases
`gidney_classical_action_with_reverse_target_0` and `_target_1`). It keeps this import path for existing
importers.
-/
