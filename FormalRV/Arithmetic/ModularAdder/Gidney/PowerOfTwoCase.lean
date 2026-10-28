import FormalRV.Arithmetic.ModularAdder.Gidney.PowerOfTwoCase.PowerOfTwoAdderAndSplitCases
import FormalRV.Arithmetic.ModularAdder.Gidney.PowerOfTwoCase.FrameRestorationAndUnderflowFlag
import FormalRV.Arithmetic.ModularAdder.Gidney.PowerOfTwoCase.WidenedModAddPipeline
import FormalRV.Arithmetic.ModularAdder.Gidney.PowerOfTwoCase.PerStepAndCascadeFrames

/-!
# Power-of-two case and building blocks of the Gidney modular adder

This module re-exports the building-block proofs of the Gidney modular adder, split into four submodules
in the same namespace. `PowerOfTwoCase.PowerOfTwoAdderAndSplitCases` gives the power-of-two constant add
`patched_adder_add_const_pow2`, the underflow flag and `conditionalAddConstGate_target_decode`;
`PowerOfTwoCase.FrameRestorationAndUnderflowFlag` the bundles `conditionalAddConstGate_clean`,
`addConstGate_clean` and `subConstGate_clean` and the bounded-sum underflow flag;
`PowerOfTwoCase.WidenedModAddPipeline` the arithmetic correctness `modAddConstArithmeticSpec_correct` and
the per-step decodes; and `PowerOfTwoCase.PerStepAndCascadeFrames` the frame lemmas of the adder's bit
steps and cascades.
-/
