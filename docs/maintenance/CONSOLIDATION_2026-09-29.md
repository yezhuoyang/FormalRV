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
- **Shared lake build:** see [Shared lake build](#shared-lake-build-after-the-install) (two install regressions, both fixed).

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

Entry supplied by formalrv-11.

- **Committed** (owner-approved: this lane's own files only):
  - Lean `FormalRV/Compile/SysPasses/`: `Syscall`, `Reorder`, `SyscallOrder`, `Layout`,
    `Capacity`, `Ladder`. No `sorry`, and no other module imports them.
  - `docs/design/QEC_TO_SYS_PASSES.md`.
  - The GE2021 attribution report
    (`FormalRV/Audit/GidneyEkera2021/Resource/Reports/RUNTIME_GAP_ATTRIBUTION_2026_09_29.md`),
    its tools (`Resource/Tools/sysprog_span.py`, `sysprog_span_terms.py`, `r2_span_terms.py`,
    `make_staged_inputs.py`) and its machine, contract and paper-point inputs
    (`Resource/Inputs/RuntimeGap/`).
  - The corpus harness `scripts/check_staged_corpus.py`.
- **Not committed: the OCaml.** The code is `compiler/lib/sysc*.ml`, `compiler/bin/qec_sys_staged.ml`
  and its `bin/dune` stanza, all untracked. `HEAD`'s compiler builds on its own, and adding these
  files breaks that build. They use shared changes that are not committed yet:
  - `Qec_ast`: the family fields `fan`, `mfan`, `lsel`, `pdest`, …, and
    `expand_negated_frames_file`;
  - `Factory_decl`: `of_text_named` and `declaration_named`;
  - `Gexpr.tight_division`;
  - `Sys_ast`: `listing_tables` and `register_table`;
  - the untracked `Rotation_synthesis`.

  The files can be committed together with those changes.
- **Hunks in shared files, not committed for the same reason:**
  - `rules1.ml`: `lower_autoccz` dispatch at the two fusion sites of `lower_step`;
  - `optional_passes.ml`: `autoccz` is selectable;
  - `bin/qec_sys.ml`: loads `spec factory_autoccz`;
  - `QPPM_TO_QEC_PASSES.md`: the AUTOCCZ row and §8.5;
  - GE2021 `Resource/README.md`: one link line.
- **Cleanup (21:40–22:20).**
  - Removed the debug and fault-injection hooks (`SYSC_DEBUG`, `SYSC_MUTATE`, `SYSC_CLOCKSTAT`,
    `SYSC_STMTPROF`) and the `distinct-bases` option. That option reached 3.78 ms against
    3.91 ms per runway MAJ step, on an assumption P6 cannot prove, and no reported figure used it.
  - Output unchanged: the VM-run GE2021 listing recompiles byte for byte. The three figures
    re-evaluate to 246.174 d, 193.779 d and 127.347 d. `test/fused_cx.exe` passes, and the corpus
    through the relocated harness gives 52/66 on both VMs and 64/66 on the OCaml VM, the same
    14 failures as before.
  - `compiler/_scratch/sysc` deleted.
- **2026-09-30 (owner: "close 100 percent", then "stop and consolidate"):**
  - Figure: **24.74 d** (2.137 × 10¹⁵ ns), down from 127.3 d. It is a P6 bound certified by C2
    (1,456 helper checks, 115 merges, 0 unverified), C4 and C6.
  - The GE2021 attribution is closed at 100%: at most 1.4× on the paper's side (the double-access
    lookup), 1.06× our routed round, and the rest our schedule, itemized in the report.
  - The passes are in `docs/design/QEC_TO_SYS_PASSES.md` §4.6b–§4.6c:
    - `pack-loops`;
    - carried `.qppm` preconditions (`prepare_qec --requires`, owner decision);
    - the exact recursion span;
    - quotient reasoning with Farkas certificates;
    - trip-count bounds;
    - the VM-conformance rules.
  - VM: not admitted. The refusals come from VM abstractions:
    - with a symbolic rank, the VM charges a recursion's sibling calls together;
    - it cannot split a choice on a truncated subtraction in two loop indices (the unlookup grid).
    The opt-in `recursion-share` variant (26.74 d) reaches the grid. formalrv-d5 judged a
    trip-by-trip VM fallback sound; it is deferred.
  - Corpus: 52/66 on both VMs and 64/66 on the OCaml VM, identical case by case.
  - Committed: the design doc and the report.
  - Not committed, for the reason above:
    - the OCaml (`sysc*.ml`, `requires.ml`, `qec_requires.ml`, `bin/qec_sys_staged.ml`);
    - the `.qec` `requires` line's hunks in `qec_ast`, `qec_print`, `qec_text_input`, `rules1`,
      `lower_passes`, `ssa_check`, `spacelike_pass` and `prepare_qec`.
  - `compiler/_scratch/sysc` deleted again.
- **2026-09-30 evening (owner: "close the still open gaps; admit what is too hard"):**
  - The optional `late-items` pass (§4.6d of the design doc) cuts the MAJ pitch from 166 to 102.5 µs.
    GE2021 goes to **23.94 d**. The corpus is unchanged.
  - Admitted, with reasons in the report and in §4.6d:
    - the magic-state wait in the UMA and lookup steps;
    - a recursion step overlapping its children;
    - merged rounds;
    - VM admission and the VM-bound costs.

## GE2021 figures that stand (paper point)

| Compiler | Configuration | Runtime | Status |
|---|---|---|---|
| staged (formalrv-11) | every 2q gate routed, plain CCZ, 1000 ns routes | 246.2 d | admissible |
| staged | AutoCCZ | 193.8 d | admissible (bound); VM admission: no verdict within a 3 h run (no refusal) |
| staged | AutoCCZ, 100 ns routes, layered rounds | 127.3 d (382× the paper's 8 h) | admissible (bound); VM admission not run |
| staged | the same plus `pack-loops`, carried preconditions and `late-items` (2026-09-30) | **23.94 d** | admissible (bound, C2/C4/C6); the VM refuses on its own abstractions (`QEC_TO_SYS_PASSES.md` §4.6c) |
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

Exited 2026-09-30 12:15 after about 18 hours (`BUILD-EXIT=1`; 11,753 of 11,755 jobs; log
`compiler/_scratch/parity_lean/install_build.log`; failed modules in `install_build_failed.txt`).

- **93 modules failed.**
- **Two were caused by the install; both are fixed and committed:**
  - `Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComFF`: its `cifPar` `isSome` case rewrote
    with the wrong hypothesis (`28bec2ff`).
  - `QParam.ExD_CtrlEmbedIte`: a second induction lacked the `cifPar` arm (`a4a1a7e6`).

  Neither module was in the scratch mirror's closure.
- **The other 91 failures predate the install.** No error mentions `cifPar` or `parityC`. Where
  a file carries this session's arms, the arms compile and the errors lie elsewhere; four were
  already failing in the pre-install baseline.
  - Stale `rfl`/`decide` pins against regenerated artifacts: the DJ and Grover
    `ArtifactIsTheCompilation`, `NparHPin`, `OutcomeCompilationBudget`, `PPMSyntaxPins`,
    `RenderCheck`, `ReadCellLowering`, the Gidney2025 `ResourceWitness*` pins and the
    `CompilerExport` `Checked*` and `Generated*` pins.
  - Other sessions' constructor and API changes:
    - the record-based `cif` lowering: `CircBaseComCPTP`, `CircPairFragment`, `HoareDensity`,
      `SweepDeferral`;
    - the `Circ.call` and `Circ.inv` changes: `CallInv` and the `QParam` Ex files;
    - a `frame` arm in QEC Kernel;
    - `ifLt` in `CostSymFast`;
    - removed constants.
  - Parser and listing refusals: `modmult.prog`, `Shor.sysprog`, and `ShorLegacy.prog` in
    `ParserCheck`.
  - A spec-interface change in `SpecSatWeld` and the placed-adder contract in
    `HoareLoop1AdderContract`; formalrv-03 has fixed the latter.
- **Not re-checked by this build.** These modules were skipped behind failed dependencies, and
  their oleans still date from 2026-09-28 or 2026-09-29:
  - GE2021 `PrintedSpec`, `ArtifactMeetsSpec`, `TopRwFinal` and `Validation/PaperPointRequires`;
  - CainXu `PrintedSpec` and `PaperPointRequires`.

  The next whole-tree build (formalrv-5f, queued) re-checks them together with the two fixes.

## Open, not started

- **Record-parity cost through elaboration (found by formalrv-3c, 2026-09-30).**
  - The defect: `elab_cifPar` (`QParam/Elab.lean`) unrolls `cifPar` into one `cif` per record,
    and `Circ.costN?` charges a `cif`'s body per cell. A caller costed through its elaborated form
    therefore counts the parity body per selected record, e.g. `ge2021UnlookPhaseup` via
    `maskedPhaseParity`. `RECORD_PARITY_GUARD.md` §7 requirement 1 ("resource counting must not
    count the unrolled cifs") is not met once elaboration runs.
  - Unaffected: the unelaborated body costs, the semantic rows (proved on the lowered per-record
    chain) and the OCaml compiler and VM, which charge the body once.
  - Fix (owner: "fix it now"; verified in scratch on 2026-09-30; **installed 2026-10-01 00:05:42**,
    after formalrv-5f's combined build exited at 00:04:49; snapshot
    `compiler/_scratch/parity_lean/pre_install_backup_1001/`). **Whole-tree check (formalrv-5f's
    build 2, exited 2026-10-01 09:21:40): 94 failures, down from 96, none new.** RecordFragment and
    TwoSemanticsBridge now pass. The 17 installed modules, GroundParity, GroundSound, CircGround,
    Grover Depth/GadgetSpec and both papers' PrintedSpec (11 accepts, 0 rejects),
    ArtifactMeetsSpec(CT), TopRwFinal and PaperPointRequires all build. Not committed yet (the owner's call):
    `Circ.instantiate`
    keeps a parity whose body is a parity leaf that does not read the binder as one ground node.
    The node has a literal count, literal record and selection tables over the binder
    (`GExpr.parTable`), and the body elaborated once. Any other parity still unrolls. The design is
    in `RECORD_PARITY_GUARD.md` §7.1.
    - Scratch tree: `compiler/_scratch/parity_lean` (patches `p61`–`p72`, `p62_fix1`–`fix5`;
      `install.py` is hash-checked). It installs 17 files:
      - GateLang, Elab, CircSyntax, CircIR, CostEnvCongr, LoweringEnv, LoweringDomain, GroundArrays;
      - GroundSource, SourceSubst, SourceScopedSubstitution;
      - CircBaseComBridge, RecordFragment, CircGround;
      - Grover Depth and GadgetSpec;
      - Gidney EnvLower (one line, at formalrv-03's request).
    - Scratch wave e10 (668 modules: everything mentioning `cifPar`, plus the GE2021 critical path)
      gave 656 ok and 8 failed.
      - 2 failures were this fix's and are repaired: CircGround and GroundArrays.
      - 6 predate it: TwoSemanticsBridge (formalrv-03 is fixing it), PPMCountSym, CallInv,
        Ex2_Adder, ParserCheck (`ShorLegacy.prog` round trip) and CircPairFragment.
      - GE2021 `ArtifactMeetsSpec`, GroundParity, GroundSound, SourceSubst and RecordFragment pass.
      - Wave e11 (1,368 modules, the GroundArrays dependents: the CainXu `Semantic` tree): 1,368
        ok, 0 failed. CainXu `PaperPointRequires`, `ArtifactMeetsSpec`, `ArtifactMeetsSpecCT` and
        `PrintedSpec` pass.
    - Also found and fixed:
      - `RecordFragment` lacked `cifPar` cases in five inductions. These came from the 09-29
        install (`4476dede`); its `dSafe` `.seq` restatement predates that install.
      - `Circ.wires` now holds a parity's body once at `v = 0`. Grover's `opSupports_mem_wires`
        needs this, because `opSupports_countP_eq_costN_toff` pairs the supports walk with
        `costN?`, which charges the body unconditionally.
    - New for the GE2021 rows (formalrv-3c): `costN?_cifPar` and `costN?_keptParity` in
      `CostEnvCongr`.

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
