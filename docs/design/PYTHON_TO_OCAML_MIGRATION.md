# Python leaves the repository

[Documentation guide](../README.md) · [Evaluator inventory](../maintenance/EVALUATOR_INVENTORY_2026-10-11.md) · [Soundness audit](../maintenance/SOUNDNESS_AUDIT_2026-10-10.md) (S9, S10)

**Owner rule (2026-10-11).** "I don't like the idea to build check script/VM in python. Everything
should be built in verifiable OCaml." and "slowly transplant all python code to better, verifiable
OCaml codes, and delete Python entirely". The end state is no tracked `.py` file. The way there is
gradual, trust path first.

## Rules while the migration runs

- No new Python file, and no extension of an existing Python checker, guard or evaluator
  (`AGENTS.md`, "Checkers and evaluators").
- A Python tool is replaced by OCaml (`compiler/`, `ftq_vm/ocaml`, with dune tests) and deleted in
  the same change or the next; it does not stay as an "oracle" or a fallback.
- A replacement is checked against the Python tool it replaces before that tool is deleted: the
  same answers on the committed corpus and on generated cases (the method of
  `docs/design/VM_COMPILER_PERFORMANCE.md`). Where the two disagree, the disagreement is a finding
  to settle, not something to copy.
- Porting a rule into the resource VM changes what the VM admits: it goes through the soundness
  rules (an independent attack, the corpus identical except intended refusals, the paper listings
  re-run) and the owner's decision per rule.
- The budget: `docs/design/python_budget.txt` holds the number of tracked `.py` files. CI fails when
  the tree has more (`duplication-guards` job, a shell step). A change that deletes Python lowers
  the number in the same commit; nothing raises it.

## Baseline (2026-10-11): 672 files, 106,716 lines

| Area | Files | Lines | Stage |
|---|---|---|---|
| `ftq_vm/backend/` (two engines over a retired listing dialect, a YAML device VM) | 55 → 0 | 19,230 | 1, deleted 2026-10-11 |
| `ftq_vm/test_*.py` (146 of 169 exercise only the Python VM) | 169 → 78 | 15,369 | 1, two waves 2026-10-11 |
| `FormalRV/Audit/CainXu2026/` (span evaluators, generators, runners) | 93 | 13,073 | 1 (evaluators), 2–3 (rest) |
| `scripts/validation/` | 35 | 11,427 | 2 |
| `FormalRV/Examples/` (per-example drivers and case builders) | 82 → 0 | 8,792 | 1, deleted 2026-10-11 |
| `scripts/checks/` (guards, the equivalence and stale-build checkers) | 26 | 6,747 | 2–3 |
| `FormalRV/Audit/GidneyEkera2021/` (span evaluators, gap-study tools) | 28 | 4,538 | 1 (evaluators), 2–3 (rest) |
| `ftq_vm/*.py` (the text VM `sysprog.py`, analyses, audit runners) | 33 → 15 | 4,413 | 1, audit runners deleted 2026-10-11 |
| `scripts/*.py` (runners, `program_sources.py`, the duplication runner) | 17 | 3,642 | 2–3 |
| `scripts/machine_admission/` (the static admission calculator) | 3 | 2,711 | 1 |
| `scripts/vm_audits/` | 37 → 9 | 2,530 | 2, 27 deleted 2026-10-11 |
| `scripts/generators/` | 9 | 2,290 | 3 |
| `docs/` (audit reproducers; 14 inventory scripts removed on 2026-10-11) | 24 → 10 | 2,019 | with their findings |
| `scripts/surveys/`, `codemap/`, `tests/`, `artifact_checks/`, `cliffordt/`, `rewriters/`, `noise/`, `build/` | 39 | 7,465 | 3 |
| `ftq_vm/differential/` | 9 | 899 | 2 |
| `FormalRV/Audit/Gidney2025/`, `FormalRV/Shor/`, `FormalRV/Arithmetic/`, `compiler/` | 14 | 1,736 | 2–3 |

## Order

1. **Trust path.** Everything that judges a listing or produces a reported figure.
   - The rules the Python text VM enforces and the OCaml VM does not (finding S9): per-rule results
     first, then the ports the owner approves, then the Python-only test cases become dune tests
     over fixture listings, then `ftq_vm/sysprog.py`, the analyses built on it and their tests go.
   - `ftq_vm/backend/`: retired dialect; deleted after a reference check (done 2026-10-11).
   - The span evaluators and the admission calculator behind report figures (finding S10): the
     figures are re-derived from the OCaml VM or the compiler's report, then the Python goes.
2. **Result-gating checkers.** `scripts/checks/check_perf_equivalence.py`,
   `scripts/checks/invalidate_stale_program_reads.py`, `ftq_vm/differential`, `scripts/vm_audits`,
   `scripts/validation`, and the per-paper audit runners.
3. **Repository hygiene and tooling.** The duplication guards and their runner, the layout checks,
   the code map, `scripts/program_sources.py` (the OCaml reader `Artifact_io` already exists),
   generators, surveys, drivers and rewriters; last, the reproducers under `docs/` once their
   findings are closed.

## Progress

| Date | Change | Files | Budget |
|---|---|---|---|
| 2026-10-11 | Baseline | 672 | — |
| 2026-10-11 | The duplication inventory's 14 generator scripts removed (their lists stay as a dated snapshot) | −14 | 658 |
| 2026-10-11 | `ftq_vm/backend/` deleted after a reference check: 35 engine modules (the parametric listing VM, the YAML device-program VM) and 20 test files. Not Python, deleted with it: its 54 example and corpus files, `ftq_vm/requirements.txt`, five Lean scripts that wrote or read that corpus, and the CI jobs `vm` and `crosschecks` | −55 | 603 |
| 2026-10-11 | The Python VM's tests as cases of the OCaml VM's dune test (`ftq_vm/ocaml/test/cases`, 2,281 cases in 138 files: every listing the 145 Python-only test modules run, with the OCaml verdict). Deleted: the 45 test modules whose every test is such a case, on which the two VMs agree in every case, and which nothing that stays names (215 tests); and `scripts/vm_audits/audit_paper_surface_components.py` with its `VM_AUDIT.json` (the shared surface components are cases now) | −46 | 557 |
| 2026-10-11 | The VM's corpus equivalence check in OCaml (`ftq_vm/ocaml/test/vm_equiv`); the `vm-corpus` mode of `scripts/checks/check_perf_equivalence.py` removed after both gave the same totals on 644 listings in five configurations (the script stays for `vm-random` and `compiler-corpus`) | 0 | 557 |
| 2026-10-11 | The Python audit drivers and the JSON records they wrote, by owner decision ("Deleting both"): all 82 Python files under `FormalRV/Examples/`, 27 of the 36 under `scripts/vm_audits/`, 18 modules of `ftq_vm/` (the seven audit runners, the opaque-call benchmark, eight case builders, the Lean module finder, the machine-sensitivity analysis), and 46 test modules whose every VM call is a case (262 tests), those with a case where the two VMs disagree included: the READMEs that quoted a Python-only refusal now say what the OCaml VM does. 143 JSON records deleted (139 of the 199 under `FormalRV/Examples`, four under `FormalRV/Audit/Resource/PaperInputs`; 8.8 MB). Nineteen cases added for the listings three drivers ran the OCaml VM on (`cainxu_code_blocks`, `resource_paper_scale`, `system_symbolic`): 2,300 cases in 141 files | −173 | 384 |
| 2026-10-11 | `scripts/validation/legacy/` deleted (25 numerical checks of old revisions and their README; owner: no legacy, no dated code). Nothing imported them; they were cited by name in comments of 16 Lean files (below) and in three dated documents | −25 | 359 |
| 2026-10-11 | Scripts with no user left among code, CI and drivers: the audit's reproducers and the S2 design checks (`docs/maintenance/soundness-2026-10-10/`, 10 scripts with their outputs; they ran against the program before its repair), `scripts/rewriters/` (4 one-off rewriters that had run, and the record one of them wrote), four surveys of `scripts/surveys` (`census_resource_columns`, `inventory_artifact_bindings`, `measure_expr_sizes`, `survey_chain_graph`), `scripts/artifact_checks/check_zz_system_compilation.py` | −19 | 340 |
| 2026-10-11 | Three test modules that drove only the OCaml VM (`test_bounded_table_inputs`, `test_ocaml_magic_factories`, `test_ocaml_decoder_latency`; 19 tests, 79 VM runs) are 79 cases of `bounded_table_inputs.cases`, `magic_factory_contracts.cases` and `decoder_latency_model.cases`. The case form gained `inputs | TEXT` / `inputs from PATH` (the file given with `--inputs`), and a field path may index a list | −3 | 337 |
| 2026-10-11 | `test_ocaml_large_parameters` and `test_ocaml_composition` (12 tests, 135 OCaml VM runs; the Python VM was their cross-check on 50 of them, and every test passed when the cases were written): 45 cases of `large_parameters.cases` and 76 of `call_loop_ownership.cases`; the 14 hand-calculated listings were cases of other files already. An expectation may bound a whole number (`path<=N`, `path>=N`), used for the one count a test bounded | −2 | 335 |
| 2026-10-11 | `test_execution_inputs` and `test_ocaml_resource_mutations` (22 of their 24 tests, 152 OCaml VM runs with the Python VM as cross-check): 86 cases of `execution_inputs.cases` and 66 of `resource_mutations.cases`. The two tests left out tested the Python launcher (`python3 -m ftq_vm run-symbolic`, the hashes of `symbolic.py`), which goes with it. A case may require a text in a field or its absence (`contains PATH | TEXT`, `lacks PATH | TEXT`), used for the one message a test read | −2 | 333 |
| 2026-10-11 | `test_expression_sharing` (6 tests, 29 OCaml VM runs, the Python VM as cross-check): 29 cases of `expression_sharing.cases`. A field path may end in `length` (the bytes of a text), so the bounded diagnostic keeps its bound (`message.length<=2199`) and its mark | −1 | 332 |
| 2026-10-11 | Nine more scripts with no user: six of `scripts/validation` (two drawing tools, `ppm_qiskit_validation`, `check_g25_qft_basis`, and the two coherent-select Qiskit checks, which read the removed `PyCircuits/qasm/`), the two July demos of `FormalRV/Shor/CFS` and `FormalRV/Arithmetic/ObliviousRunwayAdder/verify_qasm.py` | −9 | 323 |
| 2026-10-11 | Three checks whose inputs are gone: `scripts/checks/check_claims.py` (read `claims.yaml`, not in the repository), `audit_liveness.py` (its file list names deleted modules), `check_arith_dead_code.py` (a consumer count the code map gives; it scanned the removed `Exercise/programs`) | −3 | 320 |
| 2026-10-11 | `test_ocaml_symbolic` (19 tests, 62 OCaml VM runs, the Python VM as cross-check): 62 cases of `symbolic_summaries.cases`. Its helper `program` moved to `ftq_vm/small_cases.py` for the one test that still imports it. `GE2021Masked/CONTRACTED_VM_AUDIT.json`, the Python VM's record that the test compared with, is deleted: its figures are the case's | −1 | 316 |
| 2026-10-11 | The dated reports and tools of the Cain–Xu paper folder (`Resource/Reports`, `Resource/Tools`, the dated files of `Semantic/Reports`; the Cain–Xu lane, owner instruction "all dated code and reports gone"): 93 Python files, gap-audit and sensitivity tools of the removed unary-lookup listing | −93 | 223 |
| 2026-10-12 | The three text guards that were red in CI on stale lists, with the test of the first (`check_sysprog_specs`, `test_sysprog_specs`, `check_closure`, `check_record_slot_disjoint`; owner decision: stale code is deleted, not ported). What each failed on and the two rules left without a guard: the soundness audit, S4 | −4 | 219 |
| 2026-10-12 | The build cache of the Lean suites that no target reached (`scripts/system_resource_{audit,build,cache,workspace}.py`, two tests), the two scripts that only a PowerShell driver called (`check_machine_input_cli`, `check_system_corpus_compilation`) and `validate_ppm_numeric` (the Lean emitter it needed imported a module that does not exist). With them: the nine PowerShell drivers, 1,179 Lean modules outside every build target that nothing named, the 36 manifests, and the 26 listings of `ftq_vm/listings` (the soundness audit, S5) | −9 | 210 |

## The test modules that remain (2026-10-11)

69 of 169. What each group waits for:

- 12 fully ported modules. Four are imported by a test that stays (`test_decode_batching`,
  `test_encoder_phase`, `test_shared_gadgets`, `test_split_binding`). Seven assert more than VM
  verdicts, which no case holds: ideal-circuit state vectors or densities of the scheduled gates
  (`test_declared_arena`, `test_extraction_targets`, `test_frame_native_chart`,
  `test_nested_readout`, `test_parallel_readout`, `test_streaming_maintenance`) or a Python
  retirement analysis (`test_retirement`, which imports `test_batch_machine_variants`, the
  twelfth). They go with the modules that import them, or when the owner decides that those
  assertions go with Python.
- 42 modules with a test that makes no VM call (it checks the output of a Python analysis:
  guard paths, potential SSA, decode responses) or a call that was not compared (changed in
  memory, other arguments). They go with the analyses.
- 15 modules that were not part of the comparison: they run the OCaml VM through
  `ftq_vm/symbolic.py` (those cases are OCaml VM runs already and move to the dune test as they
  are; nine moved on 2026-10-11: three that used nothing else and six that used the Python VM
  only as a cross-check; the others assert on the Python VM or a Python analysis in some test), build the compiler, or test other Python modules.

Nine modules of `scripts/vm_audits/` and six of the audit-era modules of `ftq_vm/` remain because
something that stays imports them: `audit_cainxu_code_blocks.py` (the LP24 basis generator
`scripts/generators/gen_lp24_orbit_basis.py` and `test_paper_code_constructions.py`),
`audit_resource_paper_scale.py` (three checks under
`FormalRV/Audit/GidneyEkera2021/Resource/Tools`, `ftq_vm/paper_inputs.py`),
`audit_paper_architectures.py`, `paper_factory_reference.py`, `audit_system_paper_inputs.py`
(`audit_paper_architectures.py`, `audit_paper_local_frames.py`), `audit_current_paper_extraction.py`,
`audit_paper_local_frames.py`, `audit_encoder_maintenance.py`, `library_sources.py`; and
`ftq_vm/{paper_inputs,decode_response,small_cases,gadget_service_cases,idle_maintenance_cases,mixed_call_cases}.py`
(`ftq_vm/symbolic.py` and tests). `scripts/system_resource_{audit,build,cache,workspace}.py` and the
`proofs.json` / `inputs.json` manifests they read have no caller left but the commands in the
examples' READMEs and their own two tests.

## Scripts without a user that were kept on 2026-10-11, and why

The reference check of that day (every tracked file that is not a document counts as a user) left these, each waiting for
one decision or one port:

- `scripts/check_paper_generation.py`: a result gate (the three paper `.qppm` are reproduced from their `.prog`). Its
  first check is carried by the compiler today: `main.exe progc --check` exits 1 when a unit differs or is refused
  (`compiler/bin/main.ml`), which the wrapper's header still describes as missing. What a port must keep are its other
  two checks: the GE2021 `.qec` regenerated from the stored `.qppm` (`prepare_qec`, surface code, distance 27) is
  byte-identical to `FormalRV/Audit/Resource/PaperInputs/GE2021/program.qec`, and two fresh generations of each paper
  (`prepare_qppm`) are identical.
- `scripts/noise/noise_counts.py`: evaluates the `N_L`, `N_T` of a `noise` block; the Gidney2025 faithfulness ledger and
  Cain-Xu notes name it. An evaluator: to be ported (`compiler/lib/prog_to_qppm/noise_count.ml` prints the block).
- `scripts/artifact_checks/check_artifact_canonical.py` with `scripts/emitters/CanonExprLines.lean`: is every printed
  expression its own normal form. The compiler lane decides whether `compiler/test/{canon_service_test,canon_sharing,qec_canonical_text}.ml`
  already carry the rule.
- `scripts/cliffordt/{gencerts,indep_words,iqft_budget}.py`: the generator of `CliffordTCerts.lean` and two numerical
  analyses whose results `scripts/cliffordt/README.md` records. They go as one folder with `simcirc.py` and `mutate.py`
  (named in Lean and OCaml comments) when the generator is ported or its output is declared fixed.
- `scripts/surveys/ledger_run_arbiters.py`: runs the two papers' own cost estimators (vendored Python under `Library`)
  against the proved `resource` lines of `RESOURCE_LEDGER.md`. The paper side cannot be ported; the comparison can.
- `scripts/tests/test_ge2021_{explicit_rotations,folded_tables,padded_arithmetic,recycled_exponents}.py` and
  `scripts/tests/test_system_contract_input.py`: with the GE2021 tools they import, and with the Python VM.
- `compiler/examples/multicode/check_actual_codes.py`: an experiment that imports the Python VM and calls the old
  `qec_sys` chain from a private build directory; CI does not run it. It goes with the Python VM (compiler lane,
  2026-10-11). The two Python tests of the compiler's command line that stood here are dune tests since 2026-10-11:
  `compiler/test/external_codes_cli` and `compiler/test/qec_sys_preflight`.
- `ftq_vm/differential/oracle_c.py` (how much the Python VM reads of the harness's listings): claimed with its folder by
  formalrv-70; it goes with the Python VM.

Removed without a port because another check carries the rule: `scripts/rewriters/clean_program_comments.py` (a program
file with a `#`). `scripts/check_audit_layout.py` refuses a comment in any program of `FormalRV/Audit`; outside the audit
folders nothing checks it today (0 of the 7,415 tracked program files contained a `#` on 2026-10-11), and that check
belongs to the repository guards to be written in OCaml.

## Comments still to reword (they cite scripts that are gone)

A comment edit in a low-level Lean file re-elaborates most of the tree, so these wait for the next change that rebuilds it
anyway and go in together. Each cites a script of the deleted `scripts/validation/legacy/` by name as the numerical check behind
a definition or a correction; the sentence should keep what was checked and drop the file name.

`FormalRV/Arithmetic/MeasuredAdder/MeasuredAdderNoCarry.lean`, `FormalRV/Audit/Gidney2025/Semantic/Arithmetic/Adders/{AddConstIsAddition,ConstAdders}.lean`,
`FormalRV/Core/ControlCompile.lean`, `FormalRV/Descent/CoherentPPM.lean`,
`FormalRV/QParamPPM/{Ast,QuarterRotAlgebra,QuarterRotChannel,ToCirc}.lean`, `FormalRV/QParamSpecPPM/Pins/Pins.lean`,
`FormalRV/QParamSpecPPM/Surface/SynthError.lean`, `FormalRV/Shor/Program/{GateLangLower,GidneyPrograms}.lean`,
`FormalRV/Shor/ProgramAdapters/{SignedBasisAction,SignedMaskedState,SignedRelease}.lean`.

The same batch carries the deletions deferred for the same reason (`docs/maintenance/DUPLICATION_INVENTORY_2026-10-10.md`,
recommended PR 2: `specTripleTooStrong`, `HTripleFF`, `HTripleRec`, the second `approxSpecTriple`, `runOn?`, `lowerPooled`; the
four files nothing imported went on 2026-10-11) and the stale comments of `QParamQEC/{Statements,Layout}.lean`,
`QParamPPM/Ast.lean` and `System/PPMBridge.lean`. Comments that still name the deleted `HoareDensity` are in
`QParamSpec/Basis/ZeroAtCalculus.lean`, `Shor/ProgramAdapters/GE2021/IdealQFT/StageReferences.lean` and
`Shor/ProgramAdapters/Semantics/BaseCom/CircBaseComFF.lean`.

Comments that cite files deleted on 2026-10-12: `Descent/EmitterGadgetSoundness.lean` and `Examples/DJ/PPMProof.lean`
(`validate_ppm_numeric.py`, `EmitNumericCases.lean`), `Shor/Program/QCLA.lean` (the probe `QCLASymbolicCostRSA.lean`),
`Audit/GidneyEkera2021/Resource/Logical/Gadgets/Program.lean` (the probe `ge_probe_top.lean`), `System/SysProg.lean`
(`ftq_vm/listings`), and the OCaml comment of `compiler/lib/legacy_r2/preparation_outline.ml`
(`PreparationAllocationTranslation.lean`).
