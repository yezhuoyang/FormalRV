import FormalRV.Arithmetic.ModMult.ModMultDef
import FormalRV.Arithmetic.ModMult.Internal.Encoding
import FormalRV.Arithmetic.ModMult.Internal.Spec
import FormalRV.Arithmetic.ModMult.Internal.QStart
import FormalRV.Arithmetic.ModMult.Internal.Family
import FormalRV.Arithmetic.ModMult.Internal.BitPositioning
import FormalRV.Arithmetic.ModMult.Internal.PrefixInvariant
import FormalRV.Arithmetic.ModMult.Internal.AccumulatorRange
import FormalRV.Arithmetic.ModMult.Internal.ToffoliCount
import FormalRV.Arithmetic.ModMult.ModMultCorrectness
import FormalRV.Arithmetic.ModMult.ModMultResource
import FormalRV.Arithmetic.ModMult.ShorOracle.Def
import FormalRV.Arithmetic.ModMult.ShorOracle.Correctness

/-!
# SQIR-faithful in-place modular multiplier

This module re-exports the in-place modular multipliers: `ModMultDef` defines `modmult_MCP_gate`,
which maps the data register `x ↦ (a · x) mod N`; the `Internal` modules supply its input encoding,
classical specification, `q_start` ports, verified oracle families, the bit-positioning,
prefix-invariant and accumulator-range proof layers, and its T-counts; `ModMultCorrectness` proves
`modmult_correct` and `ModMultResource` proves the exact T-count `modmult_tcount = 112·bits²`.
`ShorOracle.Def` and `ShorOracle.Correctness` add the second, Shor-layout multiplier
`modMultInPlaceShor` with its `MultiplyCircuitProperty` proof.
-/
