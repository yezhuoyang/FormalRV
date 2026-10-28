
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroDirtyFlagStageCorrectness.DirtyFlagArithmeticAndPostState
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroDirtyFlagStageCorrectness.WellTypedAndSizing
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroDirtyFlagStageCorrectness.ExactLayoutAndFlagUncompute
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroDirtyFlagStageCorrectness.BitLevelWorkspaceStateEq

/-!
# Correctness of the dirty-flag stage of the SQIR-style modular adder

This module re-exports its four submodules on `sqir_style_modAddConst_dirtyFlag_candidate`:
`DirtyFlagArithmeticAndPostState` (target decode and the clean-except-flag bundle with the flag
above the workspace), `WellTypedAndSizing` (typing at the SQIR layout, the `BasicSetting` sizing
`bits := n + 1`, and below-workspace flag variants), `ExactLayoutAndFlagUncompute` (exact
SQIR-layout corollaries and the flag-XOR and arithmetic lemmas for uncomputing the flag) and
`BitLevelWorkspaceStateEq` (per-bit facts and the function-level state equality
`sqir_style_modAddConst_dirtyFlag_state_eq`).
-/
