# Consolidation record, 2026-09-29

On 2026-09-29 the owner asked to close every open GE2021 gap. Later that day the owner asked to
stop optimizing and consolidate. This file records what was installed, how to undo it, which
figures stand and what remains open. No optimization work was started after that request.

## Installed in the canonical tree

### 1. Lean: the record-parity guard

- **What:**
  - `Circ.cifPar`, the `.prog` guard `when ⊕ v < n . (c[k] ∧ P): body`;
  - the `.qppm` parity step `parityC`;
  - soundness through the pass chain: `parity_capsule`, `GP.parity` and `condPar_sound`.
  - Design: [RECORD_PARITY_GUARD.md](../design/RECORD_PARITY_GUARD.md).
- **Files:** 126 patched files and 3 new modules:
  - `Descent/Passes/GroundParity.lean`;
  - `Descent/Passes/ObsParity.lean`;
  - `Descent/Passes/ParityInvolution.lean`.
- **Installed:** 18:27, hash-checked; no file was refused.
- **Undo:** copy `compiler/_scratch/parity_lean/pre_install_backup/` back over the tree and delete
  the three new modules listed in its `NEW_MODULES.txt`. The installer (`install.py`,
  `manifest.json`) and the patch scripts (`patches/p27`–`p60`) are in the same folder.
- **Evidence:**
  - A scratch mirror built the critical path: 622 of 622 modules.
  - It also built the wider affected set of 1,090 modules. Every failure there already failed
    before the install.
  - `compiler/_scratch/parity_lean/test/GeArtifact.lean` reproduces a parity GE2021 `.qppm` from
    its `.prog` by `qppm_kernel_rfl`. It uses only the axioms [propext, Classical.choice,
    Quot.sound].
- **Shared lake build:** see [Shared lake build](#shared-lake-build-after-the-install).

### 2. Resource VM (`ftq_vm/ocaml/resource_vm.ml`)

- **Stages SE and IQ1–IQ3 (15:16).**
  - The GE2021 IQFT is summed by region, not trip by trip. It takes 30 cpu s instead of 1,399,
    with the same runtime, peak and services.
  - A declared `step S` that does not read its own index is walked as `every S`.
  - Counts in region-summed loops are looser upper bounds.
  - Details: [DECLARED_TRIP_CLOCKS.md](../design/DECLARED_TRIP_CLOCKS.md).
  - Undo: `compiler/_scratch/vm_final/canonical_backup/`.
- **Stage SD (20:38).**
  - A streamed decode needs an input window. It holds k = ⌈N·1000/(W·bw)⌉ decoders over the
    window.
  - Details: [STREAMED_DECODE.md](../design/STREAMED_DECODE.md).
  - Undo: `compiler/_scratch/port_final/pre_install_backup/ftq_vm/`.
- **Checks:**
  - v44 suites: unchanged; `test_step` has 42 and `test_step_split` 48 pre-existing mismatches,
    as before.
  - `ftq_vm` `test_ocaml_*`: 49/49.
  - 645-program corpus: identical in every report key but cpu.

### 3. OCaml compiler (`compiler/lib`; `compiler/_build` rebuilt 20:43)

- **R2 grid-layers fix (`stepped_loop`).** A loop whose period does not read its index is closed
  like any loop. Table-guarded CZ grids under declared steps compiled with `--opt grid-layers`
  were refused before.
- **Streamed decodes derive their input.** A streamed decode prints `bits=N streamed window_ns=W`;
  readouts are batch decodes.
- **New tests:** `grid_layers` (extended), `table_guard_release` and `stream_decode_input`. All pass.
- **Undo:** `compiler/_scratch/port_final/pre_install_backup/compiler/`.
- **Rebuilt binary:** the production `main.exe` now accepts the parity step (`noise_count`
  `ParityC`).

## Staged, not installed

- **GE2021 combined source switch** (owner: formalrv-3c). One address zone instead of 418, the
  XOR-combined unlookup, and removal of `maskedPhaseFlips` and `czMasked`. Script:
  `compiler/_scratch/ge2021-onezone-20260929/edits/prog_combined.py`. It lands together with its
  re-proved rows, after the shared lake build.
- **Strict decode-before-read VM rule** (`compiler/_scratch/vm_strictdec`, `stage_sd.py`; rename it
  before any install, since "SD" is already the streamed-decode stage).
  - The rule: a value read (a guard or parity source) of bits a `measure` wrote needs covering
    decodes that complete by the read, else RECORD_NOT_DECODED.
  - Exempt: decode inputs, parity destinations, and frame-update sources. A frame XORs the raw
    bit, and the decoder's correction can follow; `--frame-updates-value` builds the stricter
    variant.
  - Results:
    - 44 handwritten cases: 0 mismatches.
    - v44 suites: identical.
    - `ftq_vm` tests: 49/49.
    - Corpus: 645 programs identical.
    - GE2021: identical.
    - Mutants: deleting the decodes refuses the 30 corpus programs whose readers are guards or
      parities.
  - No missing decode was found in the compiler's output. Not to be installed without the owner.

## Staged `.qec` → `.sysprog` compiler (formalrv-11), stopped at the owner's call

Entry supplied by formalrv-11. None of it is committed.

- **Code:** `compiler/lib/sysc*.ml` (including the new `sysc_opt.ml`) and
  `compiler/bin/qec_sys_staged.ml`, all untracked. The main tree builds with them.
- **Hunks in shared files:**
  - `rules1.ml`: `lower_autoccz` dispatch at the two fusion sites in `lower_step`;
  - `optional_passes.ml`: `autoccz` is selectable;
  - `bin/qec_sys.ml`: loads `spec factory_autoccz`;
  - `QPPM_TO_QEC_PASSES.md`: the AUTOCCZ row and §8.5;
  - GE2021 `Resource/README.md`: one link line.
- **Tests:** `test/fused_cx.exe` passes, AutoCCZ checks included. Corpus: 52/66 on both VMs, 64/66
  on the OCaml VM, unchanged by every pass.
- **Docs:**
  - `docs/design/QEC_TO_SYS_PASSES.md`: §4.6a lists every pass, §7 has the 2026-09-29 GE2021
    table, and §8 M5 is updated.
  - `FormalRV/Audit/GidneyEkera2021/Resource/Reports/RUNTIME_GAP_ATTRIBUTION_2026_09_29.md`: the
    attribution, with the staged figures as the admissible ones.
- **Open:**
  - VM admission of the staged GE2021 listing (a 3 h run was in progress);
  - merged product-and-parent rounds;
  - runway-chain call overlap.

## GE2021 figures that stand (paper point)

| Compiler | Configuration | Runtime | Status |
|---|---|---|---|
| staged (formalrv-11) | every 2q gate routed, plain CCZ, 1000 ns routes | 246.2 d | admissible |
| staged | AutoCCZ | 193.8 d | admissible |
| staged | AutoCCZ, 100 ns routes, layered rounds | 127.3 d (382× the paper's 8 h) | admissible, VM admission run pending |
| R2 | one zone, parity unlookup, grid layers, local checks | 17.54 d | comparison only |

- **Why R2 is comparison only:** its recipe leaves some two-qubit gates unrouted
  (`--local-checks`, `FORMALRV_STANDARD_ROUND`, `FORMALRV_LOCAL_ENCODER`), which the owner's
  2026-09-28 decision rules out.
- **R2 on the paper machine:** it validates with peak 19.43 M of 22.33 M qubits and 13,077 of
  14,238 decoders. Canonical R1 now honours AutoCCZ; with it R2 gives 13.95 days but exceeds
  the paper machine by 2–3%, because R2 does not fit its schedules to capacity.
- **IQFT alone:** 12,892,442,345,535 ns (3.58 h).

## Findings recorded today

- **Load refusal on the paper machine.** The cause was the program: 35,112 of its 44,521 data
  patches were 418 per-window address zones used strictly in sequence. With one zone the program
  fits.
- **Streamed decodes.** Their reaction time does not set GE2021's runtime: without streamed
  decoding the R2 runtime is identical to the digit. Conditional reads do wait for their decode.
- **Stale example pins.** The DJ and Grover `ArtifactIsTheCompilation` pins, the Primer `NparHPin`
  pins and `SystemDemos/ResourceControls` have been stale since the 2026-09-27 `.qppm`
  regeneration. The Lean compiler gives `anc[0+0+i·3+0]` where the regenerated artifact has
  `anc[3·i]`. They surface only when their imports change, because lake does not track the data
  files that `qppm_file_def` reads.
- **Guarded loops and VM footprints.** A 0/1 guard used where a loop bound belongs makes the VM's
  all-taken footprint run past a band. The staged compiler now emits the bound.

## Shared lake build after the install

In progress at the time of writing (4,351 of 4,392 jobs). Every module that has failed also failed
before the install, or reads a data file that was already stale:

- **QParam examples.** `Ex2_Adder`, `Ex3_MeasUncompute`, `Ex4_CtrlInvEmbed`, `Ex5_CallCapture`
  and `ExD_CtrlEmbedIte` fail from the earlier `Circ.call`, `Circ.inv` and `cif`-lowering changes.
  Their error counts match the baseline, and the install adds only `cifPar` arms.
- **`QParamSpec.ParserCheck`.** `Shor.prog` fails its text round-trip; the baseline has the same
  failure.
- **Stale pins.** `Examples.Grover.ArtifactIsTheCompilation`,
  `Examples.DJ.ArtifactIsTheCompilation` and `Examples.SystemDemos.ResourceControls`, as described
  above.
- **`Arithmetic.Corpus.CorpusArithResourceSmall`.** It refuses `ModMult/modmult.prog`
  ("`if` without `then`") in `QParamFromProg`/`QParamParser`; the install touches neither file.
- **`Arithmetic.Corpus.CorpusArithResourceModExp`.** `lookupVar_withVar_ne` is ambiguous between
  `QParamSpec` (ExprLemmas) and `CorpusArithResourceModMultFold`. Neither is from this install.
  The install's only import change, `GroundSound` importing `GroundParity`, does not reach this
  file.

## Open, not started

- R2 capacity-aware scheduling. The staged compiler already schedules within capacity.
- Refreshing the stale example pins by comparing against the canonicalised Lean output.
- The untracked `QParamSpecPPM` drafts, which lack a `tableMax` arm: `ClosedScopeSpine`,
  `ResourceExpressions`, `AllocatorRecordLayout` and `BackwardProductionLoopDown`.

## What is committed (2026-09-29, owner-approved: this session's own work only)

Commits on `refactor/vanilla-shor-program-layer`:

- **`4476dede`, Lean record-parity guard.** 70 tracked files:
  - 56 whole files, where only this session had changes;
  - 11 files with only this session's hunks, applied with git's context check;
  - the 3 new modules.
- **`1a324fed`, resource VM** (`ftq_vm/ocaml`: `resource_vm.ml`, `symsum.ml`, `dune`,
  `dune-project`). The VM is this session's lane.
- **The docs commit containing this file:** `DECLARED_TRIP_CLOCKS.md`, `RECORD_PARITY_GUARD.md`,
  `STREAMED_DECODE.md` and this record.

Installed and working in the tree, but not committed, because the change sits inside other
sessions' uncommitted work and cannot be separated from it:

- **Lean: this session's arms in 59 untracked files** of another session's pass-chain and
  `QParamSpecPPM` work, e.g. `Descent/Passes/Ground*`, `Kernel`, `Printed`, `Compile/*`,
  `SourceCallSubstitution`. The list is in `compiler/_scratch/parity_lean/commit_classes.json`.
- **Lean: two helper arms in `QParamPPM/Ast.lean`.** They sit in `substEWithAvoid` and the scalar
  name list, which exist only in another session's uncommitted changes. The list is in
  `commit_skipped_hunks.json`.
- **OCaml compiler.** The grid-layers fix and the streamed-decode inputs, in `rules2.ml`,
  `sys_ast.ml`, `sys_scope.ml`, `resource_schedule.ml`, `test/dune`, the untracked
  `optional_passes.ml` and `noise_count.ml`, and the new `grid_layers.ml` and its tests.
  - The files that are only partly this session's no longer match their `HEAD` versions, so a
    partial commit would not be self-consistent.
  - The exact change is in `compiler/_scratch/port_final/compiler.diff`, with `apply_compiler.py`
    and the pre-install backups.
- **`docs/README.md`.** It is untracked and shared.

A commit of the whole working tree would include other sessions' work and is their owners' and the
owner's call.
