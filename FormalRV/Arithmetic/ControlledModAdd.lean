/-
  FormalRV.Arithmetic.ControlledModAdd
  ────────────────────────────────────
  Folder aggregator for the Phase-1B micro-contract pilot
  (REFACTOR_PLAN_SPEC_DRIVEN.md §B2 / §B2.4).

  Importing this module pulls in the WHOLE pilot, including the compatibility
  file.  Downstream code should NOT do that: the point of the pilot is that a
  consumer imports the minimum it needs —

    * a correctness consumer  → `ControlledModAdd.Cuccaro.Functional`
    * a composition consumer  → `… .Functional` + `… .Ancilla`
    * a resource consumer     → `… .Cuccaro.Cost`
    * a lowering consumer     → `… .Cuccaro.Layout`
    * the legacy Shor stack   → nothing (unchanged; see `Compatibility/`)

  See `FormalRV/Arithmetic/ControlledModAdd/README.md`.

  WIRING (updated 2026-07-25): this module is now imported by the build root
  `FormalRV.lean`, so the pilot's 12 `#verify_clean` gates and the
  `legacyImplFromCertificates_eq` weld run in CI.  They previously did not:
  nothing imported the pilot, so `lake build` never compiled it and a
  regression would have been green.  It is imported from `FormalRV.lean`
  rather than from `FormalRV/Arithmetic.lean` so that the pilot still touches
  no pre-existing *arithmetic* module and no consumer of `FormalRV.Arithmetic`
  acquires it transitively.

  `FormalRV/Arithmetic/ControlledModAdd/Generic.lean` proves these seven
  predicates ARE the generic ones in `FormalRV/Contract/` (ten `↔` theorems),
  so the transport, refinement and composition lemmas there apply to every
  certificate below without restating any of them here.
-/
import FormalRV.Arithmetic.ControlledModAdd.Spec
import FormalRV.Arithmetic.ControlledModAdd.Contracts
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Def
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.WellTyped
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Bundle
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Layout
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Cost
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Functional
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Ancilla
import FormalRV.Arithmetic.ControlledModAdd.Cuccaro.Certified
import FormalRV.Arithmetic.ControlledModAdd.Compatibility.ControlledModAddImpl
