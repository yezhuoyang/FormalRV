import FormalRV.Arithmetic.ModularAdder

/-!
# Shor-layout in-place modular multiplier

This module defines `modMultInPlaceShor`, a second in-place modular multiplier distinct from
`modmult_MCP_gate`: it wraps the verified Gidney ripple-carry in-place multiplier `modMultInPlace`
from `ModularAdder` between two `reverse_register_swap` adapters, so that it takes and returns the
`encodeDataZeroAnc` layout at the Shor order-finding dimension
`multBits + (adder_n_qubits (bits + 1) + 1)`. This is the modular multiplier that Shor's
order-finding oracle consumes; the module contains definitions only.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.SQIRPort

/-- **Shor-shaped in-place modular multiplier gate.**  Three-stage
composition: SWAP → in-place multiplier → SWAP.  Takes
`encodeDataZeroAnc` input and produces `encodeDataZeroAnc` output with
the data register replaced by `(a*x) mod N`. -/
def modMultInPlaceShor (bits N a ainv multBits : Nat) : Gate :=
  Gate.seq (reverse_register_swap multBits 0 (adder_n_qubits (bits + 1)))
           (Gate.seq (modMultInPlace bits N a ainv multBits)
                     (reverse_register_swap multBits 0 (adder_n_qubits (bits + 1))))


end FormalRV.Arithmetic
