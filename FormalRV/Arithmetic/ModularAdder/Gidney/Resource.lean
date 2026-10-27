import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness
import FormalRV.Arithmetic.ModularAdder.Gidney.ControlledPipeline

/-!
# Qubit budget of the Gidney-based modular adder

This module states the resource theorems of the Gidney-based modular adder as qubit budgets.
`controlledModAddConst_wellTyped` shows that `controlledModAddConstGate` is `WellTyped` on `flagIdx + 1`
qubits for out-of-band `adder_n_qubits (bits + 1) ≤ controlIdx < flagIdx` (the widened `bits + 1` adder
block, the comparison flag and the external control), and `modMultConst_wellTyped_at_shor_dim` shows that
the multiplier `modMultConstGate` is `WellTyped` on the Shor register dimension. No T-count is proved
here: `modAddConstGate` is five invocations of the patched Gidney adder wrapped by T-free X/CX preparation
cascades, and its closed-form T-counts are in `Gidney/TimeCount.lean`.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-- **Gidney controlled modular adder — qubit budget (THE resource headline).**
For `1 ≤ bits` and out-of-band `adder_n_qubits (bits+1) ≤ controlIdx < flagIdx`,
the controlled modular adder is `WellTyped` on `flagIdx + 1` qubits (the
`bits+1`-wide adder block `adder_n_qubits (bits+1) = 3·(bits+1) + 2`, the
comparison flag, and the external control). -/
theorem controlledModAddConst_wellTyped
    (bits N c controlIdx flagIdx : Nat) (hbits : 1 ≤ bits)
    (hcontrolIdx : adder_n_qubits (bits + 1) ≤ controlIdx)
    (hflagIdx : controlIdx < flagIdx) :
    Gate.WellTyped (flagIdx + 1) (controlledModAddConstGate bits N c controlIdx flagIdx) :=
  controlledModAddConstGate_wellTyped bits N c controlIdx flagIdx hbits hcontrolIdx hflagIdx

/-- **Gidney modular multiplier — qubit budget at the Shor dimension.** The
repeated-controlled-addition multiplier `modMultConstGate` is `WellTyped` on the
Shor register dimension. -/
theorem modMultConst_wellTyped_at_shor_dim
    (bits N a multBits : Nat) (hbits : 1 ≤ bits) :
    Gate.WellTyped (multBits + (adder_n_qubits (bits + 1) + 1))
      (modMultConstGate bits N a multBits) :=
  modMultConstGate_wellTyped_at_shor_dim bits N a multBits hbits

end FormalRV.Arithmetic
