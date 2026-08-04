/-
  FormalRV.Contract
  ─────────────────
  Folder aggregator for the generic proof-obligation layer.

  **Downstream code should NOT import this module.**  Importing it pulls in both
  IR instances and therefore both IRs, which is exactly the coupling the layer
  exists to remove.  Import the minimum:

    | you need | import |
    |---|---|
    | to STATE an obligation, proof-free | `FormalRV.Contract.Obligation` |
    | to transport / compose obligations | `FormalRV.Contract.Transfer` |
    | a `Gate`-level gadget certificate  | `FormalRV.Contract.Instances.GateIR` |
    | a `Circ`-level program certificate | `FormalRV.Contract.Instances.CircIR` |
    | a MEASURED (`EGate`) certificate   | `FormalRV.Contract.Instances.EGateIR` |
    | a DENSITY-CHANNEL certificate      | `FormalRV.Contract.Instances.BaseComIR` |
    | a COMPILER certificate             | `FormalRV.Contract.Instances.CompilerIR` |

  This aggregator exists so the whole layer is reachable from a build root and
  its `#verify_clean` gates actually run in CI.  See `Contract/README.md`.

  ⚠ 2026-07-29: `Instances/CompilerIR.lean` was NOT listed here and nothing else
  imported it, so its 34 gates never ran — and under that cover it had rotted
  past compiling (three breaks, two of them from the GateLang merge's new
  `forRange*` arms changing `Circ.ctrlFree`'s equation lemmas).  Repaired and
  wired up.  The lesson is the reason this aggregator exists: an un-imported
  module with passing-looking gates is indistinguishable from a broken one.
-/
import FormalRV.Contract.Obligation
import FormalRV.Contract.Transfer
import FormalRV.Contract.Instances.GateIR
import FormalRV.Contract.Instances.CircSyntax
import FormalRV.Contract.Instances.CircIR
import FormalRV.Contract.Instances.EGateIR
import FormalRV.Contract.Instances.BaseComIR
import FormalRV.Contract.Instances.CompilerIR
