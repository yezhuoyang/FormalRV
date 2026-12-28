import FormalRV.Arithmetic.ModMult.Internal.AccumulatorRange.SwapQStart
import FormalRV.Arithmetic.ModMult.Internal.AccumulatorRange.SwapConcrete
import FormalRV.Arithmetic.ModMult.Internal.AccumulatorRange.InverseAndInPlace
import FormalRV.Arithmetic.ModMult.Internal.AccumulatorRange.CleanBundleAndAdapter

/-!
# Accumulator-multiplier swap, in-place modular multiplier and MCP bridge

This module re-exports the accumulator-range layer of the modular multiplier: the register swap on
the `q_start`-parametric and fixed layouts (`AccumulatorRange.SwapQStart`,
`AccumulatorRange.SwapConcrete`), the modular-inverse uncompute and in-place state equality
(`AccumulatorRange.InverseAndInPlace`), and the in-place clean bundle with the adapter to the
`encodeDataZeroAnc` layout and the `MultiplyCircuitProperty` bridge
(`AccumulatorRange.CleanBundleAndAdapter`).
-/
