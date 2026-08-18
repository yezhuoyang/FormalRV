/-
  FormalRV.Shor.ProgramAdapters.GE2021.Runway
  ───────────────────────────────────────────
  AGGREGATE for GE2021's carry-runway adder `gRunwayAdd`.  ZERO declarations: it only COLLECTS.

  | module | obligation |
  |---|---|
  | `Runway.Base`       | (support) the AST, the parameter environment, the four structural flags |
  | `Runway.Anchor`     | (support) the anti-lookalike link + the base-symbolic lowering |
  | `Runway.Functional` | FUNCTIONAL: `gRunwayAdd` IS `RunwayLayout.runwayAddKAt`, ∀ parameters |
  | `Runway.ValueGate`  | FUNCTIONAL (value), in pure repo-`Gate` vocabulary — no program at all |
  | `Runway.Value`      | FUNCTIONAL (value) ON THE PROGRAM — a two-line collector |
  | `Runway.Layout`     | `Contract.LayoutSafe` (`CircIR.confinedTo`), ∀ parameters, no `decide` |
  | `Runway.Cost`       | COST — the exact parametric count.  Imports NO `Contract` module. |
  | `Runway.Config6`    | the single-configuration `by decide` ancestor of the above |
  | `Runway.Witness`    | anti-vacuity — a joint witness, hence a SINK in the module DAG |

  A consumer that needs only ONE column imports that column, not this file.  In particular
  `Runway.Cost` costs 3 files to read (`CircCostLoops`, `Runway.Base`, `Runway.Cost`) and
  `Runway.Layout` costs 2.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Base
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Anchor
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueGate
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Value
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Layout
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Cost
-- the ANCILLA column (plan item 9): the invariant is `IterReady`, NOT `kCleanAt` -- see the
-- module header, which records why a `PreservesInvariant` at `kCleanAt` would be FALSE.
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Workspace
-- the SEMANTIC column on the WHOLE multi-piece register: the shipped adder ADDS (contiguous
-- decode = augend + addend), and the first Contract.FunctionalCorrect for a composite GE2021 object.
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueFold
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Config6
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Witness
-- ⚠★★★★★★ NON-VACUITY for the RUNWAY MULTIPLY-ADD's window loop (2026-08-13).  `GExpr.eval` sends
-- an unbound `.var` to `0`, so at any environment that predates the `numWinMul` split the loop
-- `forRange "k" 0 (v "numWinMul") …` is ZERO-TRIP and the whole modular exponentiation is deleted
-- while `hasCall` stays `false`.  This module is the guard `hasCall` lacks: a strictly-positive
-- Toffoli floor on the instantiated multiply-add, with the unbound environment as its attributable
-- negative control.
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.NonVacuity
