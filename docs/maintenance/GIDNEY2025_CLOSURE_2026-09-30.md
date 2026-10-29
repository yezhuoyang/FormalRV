# Gidney2025 closure record, 2026-09-30

On 2026-09-30 the owner asked to close every open Gidney2025 gap ("close all"). This record gives:

- what closed and what it assumes;
- what was installed and how to undo it;
- what stays open.

## What is proved

Every `spec` row of `FormalRV/Audit/Gidney2025/Gidney2025.prog` on the path from the top
program to its leaves is proved at its lowered body. Each row uses only the parsed pre- and
postconditions of the rows it calls; no callee is inlined. Every closing theorem depends only on
`[propext, Quot.sound, Classical.choice]`. The Lean reports have no `sorry`, `admit` or
`native_decide`, and add no axiom.

The top block `gidney2025` has these theorems, all in `Semantic/Composition`:

| Theorem | Statement |
|---|---|
| `TopRow4.top_lowering` | Under the parsed top `requires`, the parsed program lowers to `topCmd`. |
| `TopRow4.top_row` | The framed top row: from `\|0⟩` on every wire, the discrete-log rail and the accumulator rail read zero. |
| `TopRow4.top_outcomes_iff` | The parsed `outcomes` column at the program's output holds if and only if `1/8 ≤ progMass`. `progMass` is the good-pair mass of the program's own record distribution. |
| `TopRow4.top_outcomes_of_gap` | `Assumption2Gap u δ` with `δ ≤ 1/4` implies the parsed `outcomes` column. |
| `TopNonvacuous.top_premises_satisfiable` | At one concrete context, every hypothesis of these theorems holds, including the parsed top `requires` at the row's own fuel. The theorems are therefore not vacuous. |

`Assumption2Gap` is the paper's Assumption 2 (masked period finding, main.tex l.788), stated on
the program's own record distribution: `(1 - δ) · idealMass ≤ progMass`. The paper supports it
numerically and does not prove it. It stays an explicit hypothesis, as the owner decided on
2026-09-30. `idealMass ≥ 1/6` is proved (`NonzeroSuccess`).

## Spec changes the owner approved, installed with this record

All of these are in `Gidney2025.prog`:

- **Framing.** `tailAfterPrimes`, `scatterBand`, `gGradientPrep`, `gQftStage` and `gQftMeasure`
  become spectator-framed coherent families (`∀α`, `Σ z`). The two readouts are conditioned on
  their record (`given … / outcomes none`). Approved 2026-09-29.
- **Table laws.** `gOnePrime`, `gPrimes`, `gApproxModexp` and `gidney2025` state the Tanf/Tbar
  lookup-table laws their callees require. Approved 2026-09-29.
- **`gOnePrime` repairs.** The earlier records are spectator slices, and `cl ≤ W3a*w3` becomes
  `W3a*w3 ≤ cl`. Approved 2026-09-30.
- **Top `requires`.** It carries the four `gApproxModexp` conjuncts it lacked: Fermat, the
  `pyLoop2` window, `pyLoop3` correctness, and the `dlogAfter` bounds. Approved 2026-09-30.

## Satisfiability of the new top `requires`

The approved changes invalidated the old admissibility witness, whose toy tables had overlapping
regions and whose `cl = 17 < W3a*w3 = 18`. It was rebuilt with honest tables:

- `Resource/Logical/Witnesses/WitnessPoint`: the point is `cl = 18`, with disjoint table regions
  `offL3c = 1024`, `offL3b = 2048` and `offL4 = 7168`, and record base `top = 295`.
- `WitnessTables` (generic): an ANF table read back through the parsed fold reproduces any
  function, `anfFoldN_anfTab`. The bit-transposed table satisfies the Tbar/Tanf bit law,
  `tbarOf_bit`. Both proofs are structural, with no enumeration.
- `WitnessTablesAt`: the constructed `tanfW`/`tbarW` satisfy the two table-law conjuncts for every
  index (`leaf57_holds`, `leaf58_holds`).
- `ResourceWitnessAdmissible.gidney2025_admissible_point_satisfies_its_parsed_requires`: all 59
  conjuncts hold at every fuel of at least 400.
- `…column_is_satisfiable_at_the_admissible_point`: the resource column is priced at that same
  point.

## Installed

The installer is `compiler/_scratch/gidney-install-check/install.py --apply`. It snapshots every
file it replaces or edits into `compiler/_scratch/gidney-install-check/snapshot-<time>/`.

- **The `.prog` edit.** The reviewed file is `compiler/_scratch/gidney-framing-20260929/Gidney2025.framed2.prog`
  (sha256 `245c6545…`); the base was sha256 `4d6885c4…`.
- **126 new modules:**
  - `Semantic/Primes/Coherent` (new directory, with a README);
  - the `Approx*`, `Tail*`, `Top*` and `ScatterBandFramed` modules in `Semantic/Composition`;
  - `Semantic/Readout/Fourier/Qft*`;
  - `Semantic/Preparation/GradientPrepFramed`;
  - `Semantic/Loops/Loop1/Coherent/HoareLoop1CohPair`;
  - `WitnessPoint`, `WitnessTables` and `WitnessTablesAt`.
- **20 repaired modules**, which the approved spec changes or earlier shared changes had broken:
  - Admission proofs, which now carry the table laws and the amplitude binder: `HoarePrimeAdmission`,
    `HoareQftAdmission`, `HoareReductionAdmission`, `HoareArithmeticAdmission`,
    `HoarePrimeStepAdmission`, `HoarePreparationAdmission`.
  - `HoarePrimeLoopCompatibility`, which reads the compatibility clause off the top guard.
  - `HoareAdmissionDefinitions`: the closure list gains the 8 table-law definitions.
  - `ResourceWitnessAdmissible` (rewritten).
  - Old unframed row pins and theorems removed; the framed modules prove those rows:
    `HoareQftStageContract`, `HoareQftMeasureValues`, `HoareTailRow`, `ScatterBand`,
    `GradientPrep`, `OutcomesChain`. `HoareAudit` now names the framed blocks.
  - `ResourceWitness` and `ResourceWitnessApproxSum`: the numeric cost pins were re-measured.
    Only the Clifford count moved; every structural claim holds.
  - `Shor/ProgramAdapters/Gidney2025/Program/HoareDensity` and
    `Shor/ProgramAdapters/Semantics/BaseCom/CircBaseComCPTP`: the `.cif` and `measure` cases now
    follow the record-indexed lowering. `wireOK`'s `measure` clause states the record wire's bound.
- **Retired**, by the owner's decision of 2026-09-30: `Semantic/Primes/HoarePrimeState/Entry/ExitHandoff`.
  These state the pre-repair slice model. Their three imports were removed from
  `Audit/Semantic/Shared/Composition/Hoare.lean`.
- **Root import:** `import FormalRV.Audit.Gidney2025.Semantic.Composition.Top.TopNonvacuous`.
- **Trace drops:** `compiler/_scratch/gidney-install-check/drop_traces.py`, from
  `trace_drops.txt`. It drops the `.trace` of the 74 modules that read the `.prog`/`.qppm`, as
  `scripts/build/build_hoare.py` does.
- **Undo:** copy the snapshot folder back over the tree, then delete the 126 new modules, which
  are the non-replaced files under `stage/`.

## Evidence before the shared build

- A scratch mirror (`compiler/_scratch/gidney-install-check/olean`, whose cwd `root/` carries the
  new `.prog`) compiled the 63 main modules that unfold the changed rows. It also compiled all
  staged modules in dependency order, and every `#verify_clean` accepted.
- The shared combined build ran after formalrv-5f's install, with formalrv-25 regenerating
  `Gidney2025.qppm`: see [Shared build](#shared-build).

## Shared build

### Build 1: formalrv-5f's combined build

The build ran from 2026-09-30 12:58 to 2026-10-01 00:04 and exited with `BUILD-EXIT=1`. Its log is
`compiler/_scratch/stage-design/lean/log/combined_build.log`, with a NUL-stripped copy in
`combined_build.final.txt`; the failed modules are in `combined_failed.txt`.

- **This install:** of the 148 installed or edited modules, 146 built in this run. That includes
  `TopRow4`, `TopNonvacuous`, `ResourceWitnessAdmissible`, every `Primes/Coherent` module and
  every repaired module, and every `#verify_clean` accepted.
  - `TwoSemanticsBridge` failed. It still described the old lowering, under which `measure`
    dropped its slot. Its `cif` step and its plain-rail control are restated for the
    record-indexed lowering: `plain_rail_records_the_slot` replaces
    `plain_rail_discards_the_slot_index`. Fixed in the tree at 18:17 (snapshot in
    `compiler/_scratch/gidney-install-check/snapshot2-20260930-181747/`). It compiles against the
    main oleans and against formalrv-d5's record-parity tree, and all 19 `#verify_clean` lines
    accept.
  - `EnvLower` built at 13:52. formalrv-d5's record-parity install then changed one line
    (00:05).
- **Whole tree:** 96 failures. 87 are in formalrv-d5's pre-install baseline of 93, with the same
  first error. Six baseline modules now pass, among them `ResourceWitness`,
  `ResourceWitnessApproxSum`, `HoareLoop1AdderContract` and `HoareDensity`.
  - 9 failures are new against the baseline:
    - `TwoSemanticsBridge`, fixed above;
    - `RecordFragment`. Five inductions lacked a `cifPar` arm, and the `dSafe` `.seq` case no
      longer matched the definition. formalrv-d5 fixed both in the record-parity install
      (2026-10-01 00:05).
    - 7 untracked drafts that other sessions' root imports pull in. None is in this install's
      import closure, which `TopNonvacuous` spans at 1,310 modules:
      - `QParamSpecPPM.ResourceExpressions`, `BackwardProductionLoopDown`,
        `AllocatorRecordLayout` and `ClosedScopeSpine`;
      - `CompilationApproximation_2026_09_05.GeneratedConstPrepCorpus`,
        `GeneratedPrintedMeasurement` and `GeneratedRetainedFrames`.
- **Readers this build did not re-check:**
  - Two modules read the `.prog` when they elaborate but were missing from the trace-drop list:
    `CompilationApproximation_2026_09_05.GidneyQftStagePacket` and `QParamSpec.IndexedBandChecks`.
    Lake does not track those reads, so this build kept their old results.
  - Both pass against the installed `.prog` in the scratch mirror, with 0 errors. The parse check
    reads all 52 Gidney rows, and the packet's 7 `#verify_clean` lines accept.
  - Both are now on the list (83 modules).

### Build 2: after the record-parity install

formalrv-5f ran `drop_traces.py --apply`, which removed 80 of the 83 listed traces. It then ran a
whole-tree build from 2026-10-01 00:06 to 09:21, which exited with `BUILD-EXIT=1`. The log is
`compiler/_scratch/stage-design/lean/log/combined_build2.log`, with a NUL-stripped copy in
`combined_build2.final.txt`; the failed modules are in `combined2_failed.txt`.

- **This install builds green.** All 150 modules of this lane that the build targets rebuilt in
  this run with no failure: the 148 installed or edited modules, `IndexedBandChecks` and
  `RecordFragment`. Every `#verify_clean` accepted. The chain ends with `TopRow4` (09:21:20) and
  `TopNonvacuous` (09:21:38). `top_premises_satisfiable` and `witness_values` use only
  `[propext, Quot.sound, Classical.choice]`, and `witness_fuel` only `[propext, Quot.sound]`.
- `TwoSemanticsBridge`, `RecordFragment` and `EnvLower` pass after their fixes.
- `GidneyQftStagePacket` is not a build target, because no root import reaches it. Its only
  evidence is the scratch-mirror check against the installed `.prog` (0 errors, 7 accepts).
- **Whole tree:** 94 failures, all of them already on build 1's list; nothing new failed. None is
  in this lane. They are formalrv-d5's pre-install baseline and the 7 untracked drafts named
  above.

## Open

- **Assumption 2**: an explicit hypothesis, not proved; see above.
- **Not in this lane, left to their owners:**
  - `Shor/ProgramAdapters/Semantics/Pair/CircPairFragment` breaks on the record-indexed `.cif`
    lowering. It also references `mxRzCell_pair`, which `CircPairRail` no longer defines, so the
    pair-rail refactor looks unfinished.
  - `Audit/Semantic/Shared/Composition/SpecSatWeld` breaks on a spec-interface change.
