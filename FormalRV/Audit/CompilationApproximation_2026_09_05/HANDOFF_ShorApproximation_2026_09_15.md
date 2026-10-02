# Shor approximation: unit bounds through retained arithmetic and readout

**Continuation:** the next accepted milestone is in [HANDOFF_ShorModularBounds_2026_09_16.md](HANDOFF_ShorModularBounds_2026_09_16.md).

## Scope and coordination

The user selected **Work on approximation here** while another task continues comparison
and modular assembly in the same checkout. This task uses a separate build workspace.
The shared ledger, main Shor handoff, comparison implementation, and saved `.qppm` were
not edited. No commit was made. Existing files were backed up before the first edit.

The approved semantics remain the explicit gadget-environment call semantics. These
changes reuse those semantics and the existing compiler and allocation theorems.

This is an accepted approximation-composition milestone. It is **not whole-program Shor
correctness**, a completed whole-program budget theorem, or completion of the three audited
programs. The final saved `.qppm` specification still requires the work listed below.

## What changed

The earlier milestone proved unit norm and Lipschitz bounds for the actual resource maps
at admitted primitive depths through three, including both signs of T. This milestone
adopts and composes those bounds under the existing backend and allocation conditions.

1. **Default retained runs.** `CitedBackwardDraft.runAt` now uses
   `PrimitiveRunBackward.packet` and `Bounds.exact`. Its signature, generated conditions,
   scope, record cursor, and allocation interval are unchanged. The former opt-in
   `CitedContractiveRun.runAt` delegates to this default, so there is one implementation.
2. **Reusable composition.** `CitedUnitBounds.lean` proves complete bound identities for
   retained calls, ascending and descending loops, and exact prefixes or suffixes.
   An exact stage here has error zero and all three amplification bounds equal to one.
   The sequence laws preserve all four fields of an approximate neighbour, including error.
3. **Actual arithmetic drafts.** `ShorPreparationUnitBounds.lean` proves unit bounds for
   instantiated masked and constant preparation calls. `ShorCarryUnitBounds.lean` covers
   controlled carry calls in both loop orders. `ShorArithmeticUnitBounds.lean` propagates
   them through the actual multiplication adder and conditional-adder assembly, including
   both preparation calls and their actual intervening allocation entries.
4. **Measurement and correction.** `ContractiveMeasurementPacket.lean` and
   `CitedContractiveMeasurement.lean` provide contractive packets for internal and printed
   retained measurements. A full readout includes its record-controlled X correction.
   Both stages use the existing recorded-measurement contraction theorem, with wire roles
   exchanged for the correction. Each target syntax uses its own allocation proof.
5. **Actual readout call.** `ShorReadoutUnitBounds.lean` constructs the retained
   `measurePhase` packet in the compiler's resolved environment, with symbolic caller
   offsets and private allocation entries. All source/target body pins are checked.
   Its generated scalar conditions are discharged by `qppm_prepare_closed`; its complete
   bound is `Bounds.exact`.
6. **QFT error retained.** `ShorQftError.full_bounds` proves that the generated inverse-QFT
   has complete bounds `phaseError n, 1, 1, 1`. It reuses the previously proved error shape;
   it does not replace the nonzero error with zero. `ShorQftError.full_fits_budget` already
   bounds that error by the printed `synthEps` expression.

The aggregate target is `ShorApproximationUnitContracts.lean`. It imports the actual
arithmetic contracts, the readout packet, and the QFT error proof. It deliberately contains
no assertion that the complete Shor program has been assembled.

## Acceptance evidence

- Target: `FormalRV.Audit.CompilationApproximation_2026_09_05.ShorApproximationUnitContracts`.
- **4,404 jobs, zero errors.**
- **74 selected exports accepted**, none missing or rejected:
  the prior six-module foundation, the changed default constructor, and the eight new modules.
- The eight new modules contain **50 exports and 665 lines**.
  All 10 affected Lean files (766 lines) pass the
  under-100-character check and contain no proof escapes.
- Provenance validation: **1033 manifest inputs,
  986 actual target inputs**; no mismatches, unrecorded inputs,
  or unresolved literal paths. The build is newer than the final snapshot.
- Independent snapshot verification: 1033 inputs, no mismatches.
- The final build's largest sampled worker used 3,690,827,776 bytes (3.44 GiB);
  no watchdog stops. `LEAN_NUM_THREADS=2` and the 8 GiB watchdog were used.
- The changed default separately passed `CitedContractiveRun` at 4,117 jobs before the
  broader arithmetic regression. Focused readout and QFT probes also passed, but the
  aggregate and provenance report are the acceptance evidence for this milestone.

Evidence root:
`C:/Users/yezhu/.codex/scratch/FormalRV-shor-unit-bounds-20260915-849/evidence/`

Key files: `ReusableCompilation.build.log`, its `.memory.json`,
`ReusableCompilation.sources.json`, `ShorUnitBounds.validation.json`,
`ReusableCompilation.source-check.json`, and `static-check.json`.

The parent directory contains `build.ps1`, `validate_unit_bounds.py`, `static_check.py`,
`publish_handoff.py`, and the before-edit backups with their hash manifest. The validator
uses the existing acceptance and provenance checks with a separate module list/report name;
it does not relax dependency closure, hash equality, or the successful-build requirement.
Failed and intermediate logs remain available but are not acceptance evidence.

## Exact remaining work

1. **Finish the remaining exact-prefix leaves.** In particular,
   `ShorMultiplicationCompare.copyFlag` in `ShorMultiplicationCompareTail.lean` is a `CCX`
   still routed through `CitedCallFrontend.localDraft` and forward production. The changed
   backward constructor does not automatically sharpen that leaf. Check its full bounds
   before asserting unit amplification for the complete comparison. The other task has now
   added `CitedContractiveForward.runAt` and used it for the final modular flag copy; reuse
   that constructor rather than creating another adapter. Its aggregate validation is tracked
   separately in the main Shor handoff. Existing comparison and controlled-comparison copies
   still require integration. `error_zero` alone is insufficient. Coordinate changes to that
   implementation with the comparison task, which owns it.
2. **Complete the actual modular prefix's bound proof.** Apply the retained-call and loop
   identities to the completed assembly, including every non-Clifford and retained-frame
   leaf. Then compose with the QFT bound and unit readout. Do not use a hypothetical exact
   prefix as a replacement for proving the bound of the assembled prefix.
3. **Complete saved-artifact transport.** Establish the final human-reviewable target
   specification in `QParamSpecPPM` for the saved `.qppm`, including the printed quantum
   and outcome approximation allowances. The actual readout call proved here uses the
   compiler's internal resolved syntax; the generic printed packets do not by themselves
   establish the whole printed gadget environment. A written `verify` marker is not proof.
4. **Preserve inherited source error for the other audited programs.** The generic full-bound
   sequence identities retain an arbitrary error. Do not turn an approximate input spec
   into an exact target spec when applying this infrastructure elsewhere.

## Build and continuation

Canonical isolated workspace:
`C:/Users/yezhu/.codex/scratch/FormalRV-shor-approximation-isolated-20260915-849/`

It has private project build outputs and a dependency-package junction to the existing
package cache. Do not build in the comparison task's workspace. Snapshot with
`snapshot_reusable.py --target FormalRV.Audit.CompilationApproximation_2026_09_05.ShorApproximationUnitContracts` and the evidence directory
**before** building, so elaboration-time literal reads and their transitive inputs are tracked.
Then use `build.ps1` with that target and `-LogName ReusableCompilation.build.log`, run
`validate_unit_bounds.py --evidence-dir`, and run the snapshot helper with `--verify`.

Use Lake from `C:/Users/yezhu/.elan/toolchains/leanprover--lean4---v4.29.1/bin/lake.exe`.
The wrapper sets `LEAN_NUM_THREADS=2` and monitors only its own descendants. Keep Lean lines
below 100 characters, use `qppm_kernel_rfl` for large reductions, and preserve unrelated work.

The exploratory readout probe workspace has a `.lake/build` junction to the canonical
workspace and a copied `overlay` for direct Lean checks. **Do not run Lake builds there**
or treat its focused logs as aggregate acceptance.

## Traps

- The compiler's resolved `measurePhase` uses internal `.meas`; the saved file uses printed
  Z measurement syntax. Pinning its internal body to `.measP` fails. Use the allocation
  theorem for the actual syntax; do not infer a semantic convention from a failed match.
- Readout is measurement **and** record-controlled correction. A measurement-only norm
  theorem does not establish the complete callee's amplification bound.
- `ResourcesReady` alone does not separate a T correction ancilla from its prefix control
  record. `PrimitiveRunContraction.guard_fresh` derives this from the allocation interval.
- Approximation needs norm bounds on arbitrary matrix differences. A theorem only about
  positive input matrices is insufficient. The block contraction proof covers the stronger case.
- Prove the C-star block argument generically, then explicitly bundle the concrete matrix
  operator-norm instances. Uncontrolled instance reduction was expensive.
- `#verify_clean` messages in a failed build are not acceptance: failed elaboration can
  leave placeholder declarations. Require the successful aggregate and provenance checks.
- The symbolic preparation and carry bounds need an increased elaborator recursion limit.
  The ascending carry proof also needs explicit placement and loop-environment arguments
  after unfolding the checked-loop adapter. These proof elaboration fixes do not alter
  theorem statements, conditions, or quantitative bounds.

## Earlier accepted foundation

The six foundational modules were independently accepted at 4,117 jobs with 23 exports,
789 manifest inputs and 689 target inputs, before the default integration in this milestone.
They are `ConditionalResourceContraction`, `TResourceContraction`, `PrimitiveRunContraction`,
`PrimitiveRunPacket`, `PrimitiveRunBackward`, and `CitedContractiveRun`.
Historical evidence remains under
`C:/Users/yezhu/.codex/scratch/FormalRV-shor-approximation-20260915-849/evidence/`.
The current aggregate rechecks that foundation against the changed default constructor.
