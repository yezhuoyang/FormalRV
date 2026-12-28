import FormalRV.Arithmetic.ModMult.Internal.BitPositioning.ControlIdxAndCommute
import FormalRV.Arithmetic.ModMult.Internal.BitPositioning.InstallBridgeAndTargetDecode
import FormalRV.Arithmetic.ModMult.Internal.BitPositioning.QStartTargetAndWorkspacePorts
import FormalRV.Arithmetic.ModMult.Internal.BitPositioning.QStartStepPosAndCarryInChain

/-!
# Bit-position facts for the modular-multiplier step gate

This module re-exports the bit-positioning layer of the modular multiplier: control-index facts,
input decoding and commute helpers (`BitPositioning.ControlIdxAndCommute`), the install-chain bridge
and one-step target decode (`BitPositioning.InstallBridgeAndTargetDecode`), the `q_start` target
decode and one-step workspace preservation (`BitPositioning.QStartTargetAndWorkspacePorts`), and the
`q_start` step-gate position facts and carry-in chain
(`BitPositioning.QStartStepPosAndCarryInChain`).
-/
