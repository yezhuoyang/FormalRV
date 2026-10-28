import FormalRV.Arithmetic.ModularAdder.Gidney.Def
import FormalRV.Arithmetic.ModularAdder.Gidney.PowerOfTwoCase
import FormalRV.Arithmetic.ModularAdder.Gidney.ForwardFaithfulness
import FormalRV.Arithmetic.ModularAdder.Gidney.ControlledPipeline
import FormalRV.Arithmetic.ModularAdder.Gidney.SwapSemantics
import FormalRV.Arithmetic.ModularAdder.Gidney.Correctness
import FormalRV.Arithmetic.ModularAdder.Gidney.Resource
import FormalRV.Arithmetic.ModularAdder.Gidney.TimeCount

/-!
# Gidney-based modular adder `(x + c) mod N`

This module re-exports the Gidney-based modular adder built on the patched Gidney ripple-carry adder,
organised as Def / Correctness / Resource: `Gidney.Def` (the gates `modAddConstGate`,
`controlledModAddConstGate` and the standalone modular multiplier), `Gidney.Correctness`
(`modAddConst_correct`, `controlledModAddConst_correct`), `Gidney.Resource` (the qubit budget
`controlledModAddConst_wellTyped`) and `Gidney.TimeCount` (the closed-form T-counts). It also re-exports
the supporting proofs `Gidney.PowerOfTwoCase`, `Gidney.ForwardFaithfulness`, `Gidney.ControlledPipeline`
and `Gidney.SwapSemantics`. This adder is verified but standalone: the verified Shor multiplier uses the
Cuccaro/SQIR family `FormalRV.Arithmetic.ModularAdder.Cuccaro`.
-/
