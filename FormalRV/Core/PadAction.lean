import FormalRV.Core.PadAction.PadActionDefinitions
import FormalRV.Core.PadAction.PadActionGateEntry
import FormalRV.Core.PadAction.PadActionComposite
import FormalRV.Core.PadAction.CCXToffoliComplete

/-!
# Action of padded gates on basis states

This module gathers the `PadAction/` submodules: `PadActionDefinitions` (the reindexing `padEquiv`,
`flipBit` and the S†/T† matrices), `PadActionGateEntry` (the entry formula of `pad_u` and the
per-gate action on `f_to_vec` basis states), `PadActionComposite` (multi-gate compositions, the CCX
prefix chain and the 7-T phase algebra) and `CCXToffoliComplete` (the full CCX action on basis
states and gate-power identities).
-/
