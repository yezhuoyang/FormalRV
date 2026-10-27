import FormalRV.Arithmetic.ModularAdder.Gidney.Def
import FormalRV.Arithmetic.ModularAdder.Gidney.PowerOfTwoCase
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness
import FormalRV.Arithmetic.ModularAdder.Gidney.ControlledPipeline
import FormalRV.Arithmetic.ModularAdder.Gidney.SwapSemantics
import FormalRV.Arithmetic.ModularAdder.Gidney.Correctness
import FormalRV.Arithmetic.ModularAdder.Gidney.TimeCount

/-!
# Gidney-based modular adder `(x + c) mod N`

This module re-exports the Gidney-based modular adder built on the patched Gidney ripple-carry adder,
organised as Def / Correctness / TimeCount: `Gidney.Def` (the gates `modAddConstGate`,
`controlledModAddConstGate` and the standalone modular multiplier), `Gidney.Correctness`
(`modAddConst_correct`) and `Gidney.TimeCount` (the closed-form T-counts). The controlled adder's
correctness and qubit budget are `controlledModAddConstGate_correct` and
`controlledModAddConstGate_wellTyped` (on `flagIdx + 1` qubits), and the multiplier's is
`modMultConstGate_wellTyped_at_shor_dim`. It also re-exports
the supporting proofs `Gidney.PowerOfTwoCase`, `Gidney.ForwardFaithfulness`, `Gidney.ControlledPipeline`
and `Gidney.SwapSemantics`. This adder is verified but standalone: the verified Shor multiplier uses the
Cuccaro/SQIR family `FormalRV.Arithmetic.ModularAdder.Cuccaro`.
-/
