import FormalRV.Arithmetic.ModMult.Internal.PrefixInvariant.OneStep
import FormalRV.Arithmetic.ModMult.Internal.PrefixInvariant.StepPositions
import FormalRV.Arithmetic.ModMult.Internal.PrefixInvariant.StateEq
import FormalRV.Arithmetic.ModMult.Internal.PrefixInvariant.CleanBundle

/-!
# Prefix invariant of the constant modular multiplier

This module re-exports the prefix-invariant layer of the modular multiplier: the one-step state
characterization (`PrefixInvariant.OneStep`), the per-position step-gate facts
(`PrefixInvariant.StepPositions`), the step and prefix state equalities with the constant-multiplier
target decode (`PrefixInvariant.StateEq`), and the clean multiplier bundle with arbitrary-start state
equalities (`PrefixInvariant.CleanBundle`).
-/
