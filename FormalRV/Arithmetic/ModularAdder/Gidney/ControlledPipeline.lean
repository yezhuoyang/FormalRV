import FormalRV.Arithmetic.ModularAdder.Gidney.ControlledPipeline.MultiplierStepBaseCases
import FormalRV.Arithmetic.ModularAdder.Gidney.ControlledPipeline.MultiplierCommuteAndReorder
import FormalRV.Arithmetic.ModularAdder.Gidney.ControlledPipeline.MultiplierCorrectness
import FormalRV.Arithmetic.ModularAdder.Gidney.ControlledPipeline.ModInverseAndSwapCorrectness

/-!
# Controlled Gidney modular adder and modular multiplier proofs

This module re-exports the proofs for the controlled Gidney modular adder and the modular multiplier built
from it, split into four submodules in the same namespace. `ControlledPipeline.MultiplierStepBaseCases`
proves `controlledModAddConstGate_correct` and the multiplier base cases,
`ControlledPipeline.MultiplierCommuteAndReorder` the commute lemmas and the single-step correctness
`controlledModAddConstGate_on_mult_input_F`, `ControlledPipeline.MultiplierCorrectness` the multiplier
correctness `modMultConstGate_correct`, the step-gate family and the swap primitives, and
`ControlledPipeline.ModInverseAndSwapCorrectness` the modular-inverse identities and the target swap of the
in-place multiplier `modMultInPlace`.
-/
