import FormalRV.Core.ApproxQFT
import FormalRV.Core.Basic
import FormalRV.Core.Boolean
import FormalRV.Core.CliffordTRotations
import FormalRV.Core.DensitySem
import FormalRV.Core.Gate
import FormalRV.Core.GateDecompositions
import FormalRV.Core.GidneyAND
import FormalRV.Core.GateQASM
import FormalRV.Core.NDSem
import FormalRV.Core.PadAction
import FormalRV.Core.QuantumGate
import FormalRV.Core.QuantumLib
-- The architecture-agnostic resource-RESERVATION algebra (abstract resource ids, `conflict`,
-- `routingQubits`, the Litinski lattice-surgery instance).  Shared by the QEC demand layer
-- (board placement / routing contention) and the System supply layer (device lanes); lives in
-- Core precisely so QEC never has to import `FormalRV.System.*` (check_layering.py R1).
import FormalRV.Core.ReservationModel
import FormalRV.Core.Semantics
import FormalRV.Core.UnitaryOps
import FormalRV.Core.UnitarySem

/-!
# FormalRV.Core

Definitions: the Gate IR, classical & quantum (matrix) semantics, gate decompositions.

This umbrella imports every module under `Core/`.
-/
