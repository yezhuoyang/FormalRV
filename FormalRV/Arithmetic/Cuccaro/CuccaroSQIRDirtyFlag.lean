import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroModularAddDefinitions
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroDirtyFlagStageCorrectness
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroCleanModularAddCorrectness
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroControlledModularAddCorrectness

/-!
# SQIR-style modular add-constant gates on the Cuccaro adder

This module re-exports the `CuccaroSQIRDirtyFlag` modules: `CuccaroModularAddDefinitions` (the clean
and controlled modular add-constant gates), `CuccaroDirtyFlagStageCorrectness` (correctness of the
dirty-flag stage), `CuccaroCleanModularAddCorrectness` (the clean gate and the control-false case of
the controlled gate) and `CuccaroControlledModularAddCorrectness` (the controlled gate, ending in
`sqir_style_controlledModAddConst_gate_clean`).
-/
