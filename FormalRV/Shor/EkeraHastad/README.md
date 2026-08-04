# FormalRV/Shor/EkeraHastad — general Ekerå–Håstad two-register period finding / short-DLP

## Purpose

The **paper-independent** Ekerå–Håstad (EH) layer: the two-register short-discrete-log
factoring math shared by *both* the Gidney2025 (CFS) and Gidney–Ekerå-2021 audits. It holds the
classical reduction (recover `p,q` from the short DL `d`), the good-pair combinatorics, the
per-run and multi-run success bounds on the paper's Born-probability formula `ehProb`, the
genuine (non-idealized) `(j,k)→d` recovery, and the expected-shots law. This is the **algorithm /
library layer** (under `Shor/`), not a paper-claim document — it was split out during the
Gidney2025 consolidation to be reused, distinct from `Shor/CFS/` (the Gidney2025-specific EH weld).

## Canonical entry points

Read these headline capstones first (all marked `#verify_clean` in their files):

- `FormalRV.Shor.EkeraHastad.EkeraEndToEnd.ehShor_endToEnd` — [EkeraEndToEnd.lean](EkeraEndToEnd.lean):
  per-run `≥ 1/8` success on the paper's probability formula, conjoined with deterministic factor
  recovery `ekera_recover_actual`. Its circuit-Born (gate-built) form is
  `EkeraHastadCircuit.ehCircuit_per_run_ge_eighth` — [EkeraHastadCircuitMeasurement.lean](EkeraHastadCircuitMeasurement.lean).
- `FormalRV.Shor.EkeraHastad.EHMultiRunSeparating.ehMultiRecover_eq_d` +
  `eh_multirun_recovery_unique` — [EHMultiRunSeparating.lean](EHMultiRunSeparating.lean): the
  **multi-run** recovery function that provably equals `d` (the non-vacuous fix for the single-run
  case, which is vacuous at GE2021's `ℓ = m − 20`; see the scope caveats in that file).
- `FormalRV.Shor.EkeraHastad.EHRecoveryComputable.ehMultiRecoverComp_eq_d` +
  `sepGoodMass_ge` — [EHRecoveryComputable.lean](EHRecoveryComputable.lean): a genuinely
  *computable* `(j,k)→d` procedure and its measured-mass connection.
- `FormalRV.Shor.EkeraHastad.EHExpectedShots.expectedShots_law` — [EHExpectedShots.lean](EHExpectedShots.lean):
  the paper's `E(shots) = (s+1)/((1−P_deviant)·0.99)` run-count law.

**Status:** each file carries its own honest scope note in its header; the single-run separating
predicate is intentionally vacuous in-regime (documented in `EHRecovery.lean` /
`EHSeparatingFraction.lean`). For the wider EH obligations research log see
[`../CFS/EKERA_OBLIGATIONS_NARROWING.md`](../CFS/EKERA_OBLIGATIONS_NARROWING.md); do not restate status here.

## Map

- **Classical reduction** — `EkeraHastad.lean` (`ekera_congruence`, `ekera_recover_actual`, `ekera_factor`).
- **Combinatorics** — `EkeraCombinatorics.lean` (good-pair count, `count_good_pairs_lower_bound_general`).
- **Success formula** — `EkeraEndToEnd.lean` (`ehProb`, per-run `≥ 1/8`).
- **Circuit / measurement** — `EkeraHastadCircuit.lean`, `EkeraHastadCircuitMeasurement.lean`
  (instantiates the reusable two-register QFT model; connects Born prob to `ehProb`).
- **Recovery** — `EHRecovery.lean` (single-run, vacuous in-regime), `EHMultiRunSeparating.lean`
  (multi-run, correct), `EHRecoveryComputable.lean` (computable), `EHSeparatingFraction.lean`.
- **Shots** — `EHExpectedShots.lean`.
- **Oracle gate** ⚠ — `EkeraHastadOracleGate.lean`, `EkeraHastadOracleCorrect.lean`: a concrete
  Cuccaro-built gate (`ehOracleGate_tcount`) that is a **non-faithful stand-in** (integer `x − y·d`,
  not modular exponentiation; development stopped 2026-06-27 — see the faithfulness caveats in-file).

## Naming

Load-bearing tokens (`Real`/`Faithful`/`Measured`/`Rev`/`Coherent`/`Ideal`/`Weld`, `eh*` = EH-side)
are defined once in the repo-root [`GLOSSARY.md`](../../../GLOSSARY.md). Folder convention: **no
aggregator `.lean`**; every file uses a per-file namespace `FormalRV.Shor.EkeraHastad.<Module>`
(the circuit-measurement file reuses the `EkeraHastadCircuit` namespace). Note the header comment in
`EkeraCombinatorics.lean` still reads `FormalRV.Shor.CFS.EkeraCombinatorics` from before the move —
the actual namespace is `FormalRV.Shor.EkeraHastad.EkeraCombinatorics`.

## Related

- **`../CFS/`** — the Gidney2025-specific EH weld and semantic core (holds a *different*
  `EkeraHastad.lean` with its own `d`/`y` conventions).
- **`../../Audit/GidneyEkera2021/`** and **`../../Audit/Gidney2025/`** — the paper-claim / resource
  audits that consume this general layer.
