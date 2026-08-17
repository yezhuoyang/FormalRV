import FormalRV.Core.ApproxQFT
import FormalRV.Core.Basic
import FormalRV.Core.Boolean
import FormalRV.Core.CliffordTRotations
import FormalRV.Core.ControlCompile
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
-- ⚠ LANE REAP 2026-08-13: `FormalRV.Core.Semantics` DELETED — it was a second, `Fin n → Bool`
-- basis-state semantics on the `Gate` IR, duplicating `Gate.applyNat`.  Its only six consumers
-- (closed 3-bit `decide` theorems in `Arithmetic/Cuccaro/CuccaroCorrectness.lean`) were constant
-- instances of parametric theorems that already existed, and went with it.  Do not re-add.
import FormalRV.Core.UnitaryOps
import FormalRV.Core.UnitarySem

/-!
# FormalRV.Core

Definitions: the Gate IR, classical & quantum (matrix) semantics, gate decompositions.

This umbrella imports every module under `Core/`.
-/
