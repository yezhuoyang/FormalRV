import FormalRV.Core.PadAction.PadActionGateEntry.EntryFormulaAndBasisAction
import FormalRV.Core.PadAction.PadActionGateEntry.PhaseGateEntries
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge
import FormalRV.Core.PadAction.PadActionGateEntry.CompositionalInverseIdentities

/-!
# Entry formula of `pad_u` and per-gate basis-state action

This module gathers the `PadActionGateEntry/` submodules: `EntryFormulaAndBasisAction` (the entry
formula of `pad_u` and the action of σx and the projectors, up to `f_to_vec_CNOT_proved`),
`PhaseGateEntries` (T, Rz, Z, S, S†, T†, skip/ID and H on basis states), `FToVecBridge`
(`f_to_vec_H_proved`, the `uc_eval` bridges, σz commutation corollaries, sequence helpers and SWAP)
and `CompositionalInverseIdentities` (repeated-gate and mutual-inverse identities at the `f_to_vec`
level).
-/
