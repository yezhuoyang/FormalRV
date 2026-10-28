import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroModularAddDefinitions
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroCleanModularAddCorrectness
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroControlledModularAddCorrectness
import FormalRV.Arithmetic.Cuccaro.CuccaroVariantsResource
import FormalRV.Arithmetic.ModularAdder.Cuccaro.Resource

/-!
# Cuccaro/SQIR-style modular adder `(x + c) mod N`

This module re-exports the Cuccaro/SQIR-style modular adder family that the verified modular multiplier
and Shor use: `Cuccaro.Def` (the gates `sqir_style_modAddConst_clean_gate` and
`sqir_style_controlledModAddConst_gate`), their correctness theorems
`sqir_style_modAddConst_clean_gate_clean` and `sqir_style_controlledModAddConst_gate_clean`
(`Cuccaro.CuccaroSQIRDirtyFlag`), `Cuccaro.CuccaroVariantsResource` (the `56 * bits` T-counts) and
`Cuccaro.Resource` (the qubit budget `sqir_modmult_rev_anc bits`). The definitions and proofs live
under `FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag`. The live path is `ModMult.modmult_step_gate` →
`sqir_style_controlledModAddConst_gate` → `modmult_MCP_gate` (the verified multiplier) → `VerifiedShor`.
-/
