/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM
  ─────────────────────────────────────────
  AGGREGATE for GE2021's segment-major QROM reader `unaryQROMSeg`.  ZERO declarations: it only
  COLLECTS.

  | module | obligation |
  |---|---|
  | `QROM.Layout`             | LAYOUT — `posSeg` + decidable injectivity.  ZERO `FormalRV` maths imports. |
  | `QROM.Config`             | (support) the configuration vocabulary `SegCfg` / `SegPre` |
  | `QROM.Functional`         | `Contract.FunctionalCorrect`, ∀ depth/width/layout/table/state |
  | `QROM.Workspace`          | `Contract.RestoresBorrowed`, `Contract.ResetSafe` |
  | `QROM.Shipped.Config`     | (support) the shipped configuration `cfg3` / `reader3` |
  | `QROM.Shipped.Lowering`   | (support) the atom-flattener transport + the one named residual |
  | `QROM.Shipped.Functional` | `Contract.FunctionalCorrect` ON THE PROGRAM |
  | `QROM.Shipped.Workspace`  | `Contract.RestoresBorrowed` / `ResetSafe` ON THE PROGRAM |
  | `QROM.Witness.Reader`     | anti-vacuity at `EGate` level — a SINK |
  | `QROM.Witness.Program`    | anti-vacuity at `Circ` level — a SINK |

  `GE2021QROMCertificate` is collected here too but is deliberately NOT split: all seven of its
  theorems are `by decide` on `Circ.runOn` at ONE configuration, every category present has the
  SAME minimal import list (`GE2021Paper` + `ProofGate`) and the same proof method, so splitting it
  would produce five files with byte-identical import blocks — fragmentation with zero decoupling.
  A single-configuration `decide` certificate has no import structure to separate.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Layout
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Config
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Config
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Witness.Reader
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Witness.Program
-- The configuration `ge2021FullShor` ACTUALLY calls (four of `cfg3`'s twelve parameters differ).
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Config
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Live.Cost
import FormalRV.Shor.ProgramAdapters.GE2021QROMCertificate
