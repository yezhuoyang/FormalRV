/-
  FormalRV.Shor.ProgramAdapters.GE2021.Adder
  ──────────────────────────────────────────
  AGGREGATE for GE2021's library Cuccaro adder.  This module has ZERO declarations: it only
  COLLECTS the independently-provable micro-certificates, which is exactly what
  `Contract.Transfer.certifiedGadget_iff` says an aggregate does — the conjunction is the
  collection of its parts and creates nothing.

  | module | obligation |
  |---|---|
  | `Adder.Anchor`     | (support) the anti-lookalike link + the single action agreement |
  | `Adder.Functional` | `Contract.FunctionalCorrect` |
  | `Adder.Workspace`  | `Contract.RestoresBorrowed`, `Contract.PreservesInvariant` |
  | `Adder.Layout`     | `Contract.LayoutSafe` (`CircIR.confinedTo`) |
  | `Adder.Witness`    | anti-vacuity (`#verify_clean` cannot see a vacuous precondition) |
  | `Adder.Adequacy`   | ★ the composed chain AST call ⟶ unitary ⟶ addition, plus INPUT COVERAGE |

  A consumer that needs only ONE column imports that column, not this file.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Anchor
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Adequacy
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Layout
import FormalRV.Shor.ProgramAdapters.GE2021.Adder.Witness
