import FormalRV.Shor.WindowedShorConnection.Obligation
import FormalRV.Shor.WindowedShorConnection.ForwardGate
import FormalRV.Shor.WindowedShorConnection.Residual
import FormalRV.Shor.WindowedShorConnection.SwapAtoms
import FormalRV.Shor.WindowedShorConnection.SwapCascade
import FormalRV.Shor.WindowedShorConnection.Parity
import FormalRV.Shor.WindowedShorConnection.Multiplier
import FormalRV.Shor.WindowedShorConnection.Headline

/-!
# Windowed modular multiplier connected to the Shor success theorem

This module imports the parts that connect the windowed modular multiplier to the headline Shor
bound. `Obligation` defines the multiplier interface `EncodeRoundTripModMul` (a well-typed gate
family that, for every invertible constant `c`, maps `encodeDataZeroAnc` of `x` to that of
`(c*x) % N`) and shows any instance gives a `VerifiedModMulFamily` and the bound `≥ κ/(log₂ N)⁴`
(`shor_correct_of_encodeRoundTrip`). `ForwardGate`, `Residual`, `SwapAtoms`, `SwapCascade`, `Parity`
and `Multiplier` build and verify the windowed in-place multiplier `windowedInplaceModMulGate`
(forward load and selected add, SWAP, inverse clear, unload), and `Headline` proves
`windowed_shor_correct` for the resulting family `windowedModMulFamily`. All parts share one
namespace, so importers get every declaration from this one module.

`Residual` also defines `WindowedCompletion`, an alternative completion-style route to the same
interface; the windowed route proved here uses its `windowedInplaceModMul_roundTrip` but not the
structure. The bound is about `windowedInplaceModMulGate`, a modular adder per window. The
count-optimal measured exponentiation of `WindowedComposed.lean`, built from `babbushLookupAdd`, is a
different circuit; `WindowedEndToEnd.lean` states the two results side by side, and
`BabbushLookupAddValueSpec` names the value fact that would join them.
-/
