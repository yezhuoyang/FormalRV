import FormalRV.Core.PadAction.PadActionComposite.PadCompositionBasics
import FormalRV.Core.PadAction.PadActionComposite.ChainValidationAndCCXPrefix
import FormalRV.Core.PadAction.PadActionComposite.CCXPrefixContinued
import FormalRV.Core.PadAction.PadActionComposite.SevenTPhaseCancellation

/-!
# Composite gate sequences on basis states

This module gathers the `PadActionComposite/` submodules: `PadCompositionBasics` (padded and circuit-level
power and inverse identities for S, T, H and the Paulis), `ChainValidationAndCCXPrefix` (the `T;T` chaining check
and the CCX prefix up to ten gates), `CCXPrefixContinued` (the CCX prefix from eleven to fourteen gates) and
`SevenTPhaseCancellation` (the `exp(iπ/4)` identities and Clifford conjugations behind the 7-T phase cancellation).
-/
