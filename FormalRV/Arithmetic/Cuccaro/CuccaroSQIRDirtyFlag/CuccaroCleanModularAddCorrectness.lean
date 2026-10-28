
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroCleanModularAddCorrectness.CleanIdentityAndTotalTheorem
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroCleanModularAddCorrectness.ControlledModAddRouteAndDesign
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroCleanModularAddCorrectness.StageHelpersAndControlFalse
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroCleanModularAddCorrectness.ParametricPorts

/-!
# Clean and control-false correctness of the SQIR-style modular add-constant

This module re-exports its four submodules: `CleanIdentityAndTotalTheorem` (the clean modular
add-constant gate correct for all `c < N`, ending in `sqir_style_modAddConst_clean_gate_clean`),
`ControlledModAddRouteAndDesign` (the masked-constant design of the controlled gate and its stage
lemmas), `StageHelpersAndControlFalse` (the controlled candidate with a false control leaves its
input unchanged) and `ParametricPorts` (the control-false lemmas at an arbitrary register start
`q_start`).
-/
