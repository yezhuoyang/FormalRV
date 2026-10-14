# Listing evaluators: inventory and decisions, 2026-10-11

[Documentation guide](../README.md) · [Duplication inventory](DUPLICATION_INVENTORY_2026-10-10.md) · [Soundness audit](SOUNDNESS_AUDIT_2026-10-10.md) (S9, S10)

**Owner decisions (2026-10-11).** (1) The OCaml VM is the evaluator of record (decided 2026-10-10). (2) The protocol rules that only the Python VM enforces are investigated rule by rule (does the OCaml VM cover it another way, or admit a violation: one reproducer each), then the missing ones are ported into the OCaml VM under the soundness rules (independent attack, corpus identical, paper listings re-run). (3) Every paper figure or audit verdict that rests on a Python evaluator is re-derived from the OCaml VM or the compiler's report, the Python result kept as an equality check; until then its report labels it as Python-evaluated. (4) The Python VM is labelled an oracle in place (no move of `sysprog.py`: 262 import sites, 66 evidence files and 5 Lean path strings); `ftq_vm/backend/` (a retired listing dialect) is retired after a reference check.

**Owner rule (2026-10-11, later the same day): no Python checkers.** "I don't like the idea to build check script/VM in python. Everything should be built in verifiable OCaml." This supersedes decision (4)'s "oracle" role: the Python VM is retired once its rules and tests are in the OCaml VM, and decision (3)'s "kept as an equality check": the figures are re-derived by OCaml tools and the Python span evaluators retired. Order, by the owner's choice (trust path first):

1. Port the Python VM's rules the OCaml VM lacks (finding S9, per-rule results first), move the 146 Python-only test modules' cases to OCaml (dune) tests, retire `ftq_vm/sysprog.py` and the analyses built on it; retire `ftq_vm/backend/`; re-derive the report figures of S10 with OCaml tools and retire the span evaluators.
2. The checkers that gate results: `scripts/checks/check_perf_equivalence.py`, `scripts/checks/invalidate_stale_program_reads.py`, `ftq_vm/differential`.
3. Last, the repository-hygiene guards (`scripts/check_duplication.py` and the checks it runs, the layout checks, the code map).

No new Python checker is added from now on (AGENTS.md).

**Acted on (2026-10-11).** `ftq_vm/backend/` is deleted: 55 Python files (19,230 lines), its 54 example and corpus files, `ftq_vm/requirements.txt`, the five Lean scripts that wrote or read that corpus (each imported a module that is not on disk) and the CI jobs `vm` and `crosschecks`. Its last state at `929effbe`: 344 unit tests passed, the three differential runs and the four crosschecks exited 0. Left in place, for the owner: the frozen `ftq_vm/listings/` (no Python reader left; `scripts/checks/check_perf_equivalence.py` still takes 21 of the 26 into its corpus), `FormalRV/QEC/Circuit/DecodePayload.lean` and `FormalRV/QEC/Codes/LiftedProduct/LPCheckCount.lean` (only the backend's crosscheck compared a constant with them), and the comments in `FormalRV/QParamSys/Parser.lean`, `FormalRV/System/SysProg.lean` and `compiler/lib/syntax/sys_ast.ml` that name the backend as history. The Python VM is unchanged in code and output: `ftq_vm/README.md`, `TEXT_SYSPROG.md`, `SYMBOLIC_OCAML.md`, the root README and the first line of `ftq_vm/sysprog.py` now say that the OCaml VM admits and that the Python VM is to be retired. Sections 1, 2, 4, 6 and 7 below describe the backend as it was.

The survey below is as written on 2026-10-11, before those decisions were acted on.


Tree read: branch `job3-oracles-20261011` at `c418ea18` (worktree `D:/formalrv_work/job3-oracles-20261011/tree`, created from `refactor/vanilla-shor-program-layer`). Date: 2026-10-11.

**Status. Stopped after the inventory; nothing in the tree was changed and nothing was committed.** The brief says to stop and propose if moving the Python evaluators is disproportionately invasive (many dozens of import sites, or generated artifacts that embed paths). Both conditions hold:

- `ftq_vm/sysprog.py` is imported by **262 Python files** (268 import lines).
- **66 committed evidence JSON files** record the path `ftq_vm/sysprog.py` with a hash, and audit gates re-check those paths.
- **5 Lean sources** hold `ftq_vm/backend/examples[/corpus]` as a string they write to or read from. Lean edits are outside this job.

The inventory also found that the Python text VM is not only a second copy of the OCaml VM, that `ftq_vm/backend/` is not an oracle for it at all, and that time figures in two paper reports come from Python evaluators the guard does not see. Sections 3 to 5 list these; section 7 is the proposal.

Not run: the `ftq_vm` test suite (nothing changed, and the machine is shared). Run: `python scripts/check_duplication.py` on the untouched head: 10 categories, all OK; listing evaluators `record 1, oracle 4, model 1, interpreter 10, driver 7`.

## 1. The evaluators that exist

"Dialect" is the listing language the evaluator reads. "Guard role" is the role in `scripts/checks/one_semantics_baseline.txt`; "unseen" means the guard does not detect it.

| # | Evaluator | What it computes | Dialect | Entry points | Guard role |
|---|---|---|---|---|---|
| E1 | OCaml VM `ftq_vm/ocaml/resource_vm.ml` (launcher `ftq_vm/symbolic.py`) | Resource upper admission with loop and call summaries: `RESOURCE_VALIDATED`, or `RESOURCE_BOUND` with `--bounds-only` | current `.sysprog` | `python -m ftq_vm run-symbolic`; `resource_vm.exe`; `point_folder verify --rerun` (`ftq_vm/ocaml/points`) | record |
| E2 | Python text VM `ftq_vm/sysprog.py` (1,279 lines; helpers `ownership.py`, `public_interface.py`) | Operation-by-operation run of a concrete program: final time, peak qubits, service peaks, and protocol rules (routes, record readiness, decodes, call interfaces, authored lower bounds). Status `PASS` or `FAIL` | current `.sysprog`, without `case`, tables, background maintenance or `streamed` | `python -m ftq_vm run-sysprog F`, `python -m ftq_vm F.sysprog`, `python -m ftq_vm.sysprog F`; `parse_source`, `expand`, `execute` | oracle (`execute`) |
| E3 | Analyses built on E2's parser and expander: `ftq_vm/guard_paths.py`, `guard_dependencies.py`, `potential_ssa.py`, `decode_response.py`, `machine_sensitivity.py` | Bounded guard-path admission, guard dependencies, SSA of potential writes, decode response bounds, per-field machine sensitivity | as E2 | `python -m ftq_vm.guard_paths F`; `audit_*` functions | unseen (entry points are named `audit_*`) |
| E4 | Backend, parametric listing VM: `ftq_vm/backend/{parse_listing,parametric,summary,causality,…}.py` | Two engines on one program, an expander (`parametric.run`) and a summarizer (`summary.summarize`), in cycles | the **legacy** printed dialect of `ftq_vm/listings/*.sysprog` (26 frozen files). `parse_listing.py:2` says "RETIRED: this parser speaks a dialect the system language no longer has" | `python -m ftq_vm.backend.{difftest,crosscheck_*,roundtrip}` | oracle (`parametric.py::run`); `summarize` unseen |
| E5 | Backend, device-program VM: `ftq_vm/backend/{models,loader,simulator,checker,…}.py` | YAML and `DEVICE-PROGRAM 1.0` simulator. Not a `.sysprog` evaluator | YAML, `.dp` | `python -m ftq_vm run\|tui\|check-cert` (the fall-through of `__main__.py`); `main.py::run` (FastAPI) | oracle (`simulator.py::run_simulation`, `main.py::run`) |
| E6 | Differential harness `ftq_vm/differential/` (formalrv-70, in progress): `sweep.py` (oracle (d), an own time sweep), `expr.py`, `oracle_c.py` (measures what E2 can read) | Written-out listings swept independently of E1 and E2 | generated listings | `python -m ftq_vm.differential.{campaign,oracle_c}` | `runner.py::run` driver; `sweep.py::sweep` unseen |
| E7 | Declared-span evaluators: `FormalRV/Audit/GidneyEkera2021/Resource/Tools/sysprog_span.py` (285 lines), `sysprog_span_terms.py`, `r2_span_terms.py`, `gap_study/fast_span.py` (526); `scripts/machine_admission/span_expr.py` (525); `FormalRV/Audit/Gidney2025/Resource/Tools/GapStudy/calltree.py`; CainXu2026 `Resource/Tools/gap_audit_2026_10_02/span_tree.py` and `gap_audit_2026_10_05/{attribution_tight,linform*,explain*,space_checks_work/header_eval,space_checks_work/live_sim}.py` | The program end and per-call spans a listing **declares**, evaluated at an inputs point; term breakdowns; a live-ancilla profile. They do not check that the schedule fits a machine | current `.sysprog` | run as scripts | unseen (outside `ftq_vm/`) |
| E8 | Static admission calculator `scripts/machine_admission/admission.py` (1,463 lines) | Idle feasibility, classical-memory terms and runtime floors of a machine point, as closed forms over the machine line and the listing's contracts. "Nothing is compiled and no VM runs" | current `.sysprog` | `python scripts/machine_admission/admission.py MACHINE LISTING INPUTS` | unseen |

`FormalRV/System/VM.lean` (`admits`, role `model`) is treated in section 8.

## 2. Who uses each

E1, the evaluator of record. The OCaml tool `point_folder` (`ftq_vm/ocaml/points/machine_point.ml`: the paper-point and sensitivity-point verdict folders; its `vm_sources` names only the two OCaml sources), `scripts/checks/check_perf_equivalence.py`, `scripts/vm_audits/{audit_cainxu_code_blocks,audit_resource_paper_scale}.py`, and 14 of the 169 test modules in `ftq_vm/`.

E2, the Python text VM. 262 importing files (`sysprog_importers.txt`; the lines are in `sysprog_imports.txt`):

| Where | Files | Use |
|---|---|---|
| `ftq_vm/test_*.py` | 157 of 169 | 11 also run the OCaml VM. In the other 146 the Python VM alone judges the fixture or the compiled program |
| other `ftq_vm/` modules | 14 | `__main__.py`, `audit.py`, `audit_{boundary,compiled_maintenance,composition,mixed_calls,parameters}.py`, `benchmark_opaque_calls.py`, `decode_response.py`, `guard_dependencies.py`, `guard_paths.py`, `machine_sensitivity.py`, `potential_ssa.py`, `differential/oracle_c.py` |
| `scripts/` | 32 | 29 in `scripts/vm_audits/`; `census_staged_vs_r2.py` (claimed by formalrv-45); `rewriters/repair_paper_extraction_helpers.py` (deleted 2026-10-11); `tests/test_system_contract_input.py` |
| `FormalRV/Examples/**` | 59 | audit drivers that write `*_AUDIT.json` beside the examples |

The imported names are `parse_source` (244 files), `execute` (208), `VMError` (195), `expand` (67): the module is also the Python reader of `.sysprog` for most audit scripts.

Other references to E2:

- Command line: `ftq_vm/test_sysprog.py:203`, `FormalRV/Examples/SizedDecode/audit.py:139`, `scripts/check_staged_corpus.py:56` and `scripts/sweep_staged_witness.py:144` (both claimed by formalrv-45). All four read the JSON keys, not the text line.
- Documents: 32 command lines in 16 Markdown files; 242 lines in 119 files name the Python VM (`py_vm_doc_refs.txt`).
- CI: `.github/workflows/ftq_vm_ci.yml:66` runs `pytest ftq_vm --ignore=ftq_vm/backend`. It does not call `run-sysprog`. `ftq_vm/known_failing_tests.txt` is empty.

E4 and E5, the backend (`backend_refs.txt`). Nothing outside the backend imports it except `ftq_vm/__main__.py:14` and `scripts/validation/legacy/validate_cainxu_lp_codes.py:317`. CI has 9 lines (`ftq_vm_ci.yml:66, 80, 87, 89, 91, 109, 111, 116, 118`). Inside the package, 80 absolute `ftq_vm.backend` import lines in 21 files. Lean sources that hold a backend path as a string: `scripts/emitters/EmitAdderDeviceProgram.lean:35`, `EmitErrorCorpus.lean:246`, `EmitQECCompiled.lean:23`, `EmitResourceCounts.lean:39, 45`, `scripts/lean_checks/CheckErrorCorpus.lean:54`. Lean comments: `FormalRV/QParamSys/Parser.lean:12`, `FormalRV/System/PPMBridge.lean:214, 217`, `FormalRV/System/SysProg.lean:708`.

E7 and E8. The three papers' gap studies (section 3). `admission.py` imports `span_expr.py`; `fill_report.py` and `admission_shim.py` of the GE2021 gap study call both.

## 3. Findings: a Python result used as a verdict or as evidence

No paper-point or sensitivity-point verdict folder takes a Python result: the OCaml tool `point_folder` (`ftq_vm/ocaml/points`) accepts only the OCaml VM's JSON. The findings below are everything else. None was changed. The owning lanes are named because each path is claimed in `docs/codemap/owners.json`.

**F1. GE2021 gap report: the run time of the baseline and of every sweep point is the output of the Python span evaluator `fast_span.py`.**
- `FormalRV/Audit/GidneyEkera2021/Resource/Tools/gap_study/sweep3.py:55-59` runs `fast_span.py`, parses `program end`, and stores it as `runtime_ns`.
- `…/gap_study/make_tables.py:328-331` takes the baseline's `runtime_ns` from `span.txt` the same way.
- Reported in `FormalRV/Audit/GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md:510-512` (column "Program end"; baseline 13.62 d) and `:771-773`.
- The report is honest about trust: `:39-40` say the baseline's VM verdict is pending and that 0 of the 48 points are VM-admitted, and the rows are labelled "compiler-checked only". The label names the compiler; the number is a Python evaluator's.
- Proposed fix (formalrv-45 and formalrv-92's lane): take `runtime_ns` from the OCaml VM's `runtime_upper_bound_ns` where a verdict exists, otherwise from the compiler's own report line (`program end at the parameter point`, which `Gidney2025/Resource/Reports/RUNTIME_ATTRIBUTION.md:173` says the compiler now prints). Keep `fast_span.py` as an equality check, and name the source in the label.

**F2. GE2021 gap report: the column "Idle data kept alive" is the verdict of the Python calculator `admission.py`.**
- `GAP_AND_SENSITIVITY_2026_10_02.md:564-572` ("18 of the 47 points fail a necessary row"), also `:125`; produced by `gap_study/fill_report.py:10-16`.
- It is a closed-form calculation, not a run, and the report says so. It is still a refusal verdict on machine points that no evaluator of record produces.
- Proposed fix: keep it, and label the column "static calculation (Python), not a VM verdict" in the table header. Give `admission.py` a baseline line in the guard with a role (section 6).

**F3. CainXu2026: the run time at the paper point is the saved output of `sysprog_span.py`.**
- `FormalRV/Audit/CainXu2026/Resource/System/Full/runtime_at_paper_point.txt` (last line `program end: … = 64133806.170 d`); cited by `Resource/Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md:198, 619-622`. The current figure is `Resource/System/README.md:34-36` (5.72e5 days, `Milestones/M6_s2_sccx_all/runtime_at_paper_point.txt`).
- Labelled "COMPILED … not a VM measurement" (`CAINXU_GAP_AND_SENSITIVITY_2026_10_07.md:18`) and "compiler-checked, NOT yet VM-validated". The reports themselves note that `sysprog_span.py` reads only top-level lines and misses the trailing readout loop (`…_2026_10_05.md:154`).
- Proposed fix (formalrv-17's lane): the same as F1.

**F4. Gidney2025: `fast_span.py` quoted as a second source that equals the VM's bound.**
- `FormalRV/Audit/Gidney2025/Resource/Reports/RUNTIME_ATTRIBUTION.md:170-173`; also `FAITHFULNESS_LEDGER.md:430` (a GE2021 figure "by `fast_span`").
- This is the oracle role used correctly: a comparison against the evaluator of record. No fix needed beyond naming the role.

**F5. Shared paper inputs: component results whose only evidence is the Python VM.**
- `scripts/vm_audits/audit_paper_surface_components.py:6, 29-30, 48, 54` runs only `ftq_vm.sysprog` and writes `FormalRV/Audit/Resource/PaperInputs/components/VM_AUDIT.json` (`COMPONENTS_PASS`).
- `FormalRV/Audit/Resource/PaperInputs/components/README.md:31` quotes it ("The independent Python VM agrees … the saved evidence is VM_AUDIT.json"), with the table at `:33-37`.
- `scripts/vm_audits/audit_ge2021_qec_input.py:18, 77, 103, 142, 149, 175` does the same for `FormalRV/Audit/Resource/PaperInputs/GE2021/QEC_INPUT_AUDIT.json` (status `GE2021_QEC_TEXT_READY_LOCAL_VM_TESTS_PASS_FULL_RESOURCE_PROOF_PENDING`, key `independent_vm`).
- Both state that no full-paper certificate exists. They are component evidence under `FormalRV/Audit`.
- Proposed fix: add the OCaml VM run as the verdict and keep the Python run as the comparison, as `scripts/vm_audits/audit_cainxu_code_blocks.py:241-256` already does (`RESOURCE_VALIDATED` from OCaml, then "independent literal VM disagrees" if the Python figures differ). `scripts/sweep_staged_witness.py:142-146` is the same pattern: the OCaml verdict decides and the Python time must equal it.
- **Acted on (2026-10-11, the driver sweep).** `audit_ge2021_qec_input.py` and `QEC_INPUT_AUDIT.json` are deleted: no current command reproduced its figures (the script was tied to a 33-gadget snapshot), and `PaperInputs/GE2021/README.md` now says so. `audit_ge2021_data_capacity.py` and `FullDataCapacity/AUDIT.json` are deleted: the figure (25,967,709 data qubits) and its seven controls are reproduced by the OCaml probe `compiler/bin/qec_data_probe`, whose command the README gives. `ResourceScale/AUDIT.json` is deleted: the RSA-width readout and its six capacity controls are cases (`resource_paper_scale.cases`). The BB18 listings of `CainXu2026Codes` and their seven controls are cases (`cainxu_code_blocks.cases`); `audit_cainxu_code_blocks.py`, `audit_resource_paper_scale.py` and the two `CainXu2026Codes/*/AUDIT.json` stay, because a generator, tests and paper-lane tools import the two scripts and `compiler/examples/multicode/check_actual_codes.py` reads the two records.

**F6. Dated shared reports that record Python VM passes.**
- `FormalRV/Audit/Resource/PaperInputs/components/SCALABILITY_AUDIT.json` (2026-09-13; statuses such as `…; VM_PASS`, `INDEPENDENT_VM_PASS`; binds `ftq_vm/sysprog.py` at `:43751, :44263`).
- `FormalRV/Audit/Resource/Reports/RESOURCE_CONTINUATION.json:111` and `THREE_PAPER_PIPELINE_CHECKPOINT.json:905`.
- Each says zero full-paper validations. Proposed fix: none to the files; they are dated history. The index that links them should say "Python VM" where it says "VM".
- **Acted on (2026-10-11, the driver sweep).** `SCALABILITY_AUDIT.json` is deleted: two deleted example drivers wrote into it and nothing that stays read it. `RESOURCE_CONTINUATION.json` and `THREE_PAPER_PIPELINE_CHECKPOINT.json` stay as dated records (the second is read by `FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_execution_inputs.py`); they still name deleted test modules and drivers by path and hash.

**F7. The root README presents a Python VM result as "the VM".**
- `README.md:463-473`: "the VM independently replays it", the command `python -m ftq_vm.sysprog FormalRV/Examples/PublicFrames/parallel.sysprog`, then "The VM reports 4 peak qubits, 4 reserved qubits, 2,000 ns and 14 operations".
- Proposed fix: show `python -m ftq_vm run-symbolic` and its figures, or keep the command and say it is the Python oracle. "Reserved qubits" and "operations" are Python-VM fields.

**F8. `ftq_vm/README.md` offers the Python VM as one of four kinds of evidence.**
- `:44` (table "Choose the evidence you need"), `:213` ("different admission policies, not interchangeable certificates"), `:237`.
- Proposed fix: state which one admits (E1) and that the `run-sysprog` row is an oracle result. The same for `ftq_vm/TEXT_SYSPROG.md:32-38`. `ftq_vm/SYMBOLIC_OCAML.md:34-35` already says "small-instance comparison oracle".

**F9. Example evidence: 62 JSON files under `FormalRV/Examples/**` record a Python VM pass as "VM evidence", some joined with Lean checks.**
- For example `FormalRV/Examples/GE2021PreparationShared/relocation_proof_audit.py:27-33` requires `RELOCATION_VM_AUDIT.json` to be `PASS` and re-hashes every path it names.
- These are regression examples, not paper verdicts (AGENTS.md: a passing component test is not a full-paper result).
- All 66 evidence files (62 here, 4 under `FormalRV/Audit/Resource`) record one of five old hashes of `sysprog.py`; none is the present file (`evidence_sites.tsv`). A gate that re-hashes by path would report "stale VM audit" today.
- Proposed fix: owner decision whether these example gates are regenerated with the OCaml VM as the judge, or kept as dated records.
- **Owner decision and what was done (2026-10-11): "Deleting both".** The 82 Python drivers under `FormalRV/Examples`, 27 of `scripts/vm_audits`, the audit runners of `ftq_vm` and 139 of the 199 JSON files under `FormalRV/Examples` are deleted. The 60 JSON files that stay are read by something that stays: seven profile files that Lean modules read (`GE2021Preparation/ServiceProfiles/*.json`, `chunk_linear.profiles.json`), 36 `proofs.json` / `inputs.json` manifests of `scripts/system_resource_build.py`, `GE2021Masked/CONTRACTED_VM_AUDIT.json` and three `expected.json` that Python tests read, and 13 files that a tool that stays writes (four case builders, two OCaml emitters, three `scripts/vm_audits` modules and one rewriter; that rewriter, the record it wrote, `PaperExtraction/PAPER_HELPER_REPAIR.json`, and `PAPER_READINESS.json`, which nothing read or wrote, were deleted later the same day, and `GE2021Masked/CONTRACTED_VM_AUDIT.json` went with the test that read it, so 57 stayed; on 2026-10-12 the 36 manifests went with `scripts/system_resource_build.py`, the seven profile files with the Lean modules that read them, and `EncoderPhase/MAINTENANCE_QUANTUM_AUDIT.json`, which nothing read or wrote, so 13 stay). The READMEs name the cases of `ftq_vm/ocaml/test/cases` instead of the records.

**F10. A design document quotes figures of the backend.**
- `.github/workflows/ftq_vm_ci.yml:9` says every figure of `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` §2 is produced by the backend commands; see that file `:19-22, :272-284, :776-784`, `docs/design/SYSTEM_LAYER_DESIGN.md:704-709`, `MachineSpectable.md:693`. `ftq_vm/backend/tests/test_documented_numbers.py` pins them.
- The guard defines `oracle` as "no result is quoted from it" (`check_one_semantics.py:258`), so the baseline's `oracle` lines for the backend contradict these documents. See section 4.

## 4. Where "test-only oracle" does not fit

**The Python text VM checks rules that the evaluator of record does not have.** Route before a two-qubit gate (`ROUTE_REQUIRED`), decoded records before a parity (`DECODE_REQUIRED`), `PENDING_SYNDROME`, record readiness in full, the authored lower bounds (`runtime_min`, `qubits_min`), call interfaces. Sources: `ftq_vm/README.md:49-55`; `docs/design/QEC_TO_SYS_PASSES.md:30` (R2-1) and `:1556-1557` (F17, F18: "The OCaml VM is resource-only. It accepts a dropped route, a dropped measurement, a round loop one trip short and a dropped decode loop; the Python VM refuses those"); `FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery/DESIGN_parallel_surgery.md:187` ("A routed figure is validated by the Python VM only"); `FormalRV/Audit/Gidney2025/Resource/Reports/RUNTIME_ATTRIBUTION.md:174-178` ("Routes are not independently checked … This is a gap in the independent check, and it applies to GE2021 and CainXu2026 as well"). So after the relabel, no evaluator of record holds these rules. That is true today for every paper-size listing, because the Python VM cannot walk them; the relabel makes it explicit. Owner decision: accept that the protocol rules live in the staged compiler's checkers (C4, L1, L2b) and in an oracle, or ask for them in the OCaml VM.

**In most of the test suite the Python VM is the judge, not an oracle for the OCaml VM.** 146 of 169 test modules run only the Python VM; 14 run the OCaml VM. "Kept for tests" is accurate. "Compared against the evaluator of record" describes 11 modules.

**`ftq_vm/backend/` is not an oracle for the OCaml VM.** It cannot read any listing the OCaml VM reads: `ftq_vm/backend/parse_listing.py:2, :33` and `FormalRV/System/SysProg.lean:708-714` (0 of 26 files under `ftq_vm/listings/` contain a current-language construct; its cost model is in cycles). Its two engines are tested against each other. Its own `ftq_vm/backend/__init__.py:33-37` says the right end state is `ftq_vm/legacy/` and explains why it was not moved. `docs/codemap/areas.json` already gives both backend components the status `legacy`. The accurate role is `legacy`, which the guard does not have.

## 5. Duplicates found on the way (not in this job's scope)

- `scripts/machine_admission/span_expr.py` and `FormalRV/Audit/GidneyEkera2021/Resource/Tools/gap_study/fast_span.py` differ in 9 lines. One is a difference of meaning: `fast_span.py:444-445` lets a callee's declared span read the program's parameters and `span_expr.py:444` does not. `admission.py:45` calls it "a copy".
- `FormalRV/Audit/CainXu2026/Resource/Tools/gap_audit_2026_10_05/{explain,explain2,linform,linform2,skel}.py` were repeated under `sensitivity/`, and `linform2.py` again under `sensitivity_verify_work/` (the whole folder `Resource/Tools` of Cain–Xu was deleted on 2026-10-11 with the listing it studied).
- E7 holds three separate parsers of `.sysprog` spans (`sysprog_span.py`, `fast_span.py`, `span_expr.py`); the other E7 tools import one of them.

## 6. The guard

`scripts/checks/check_one_semantics.py`, category "listing evaluators" (`:244-312`). A site is a Lean `def` named `run|exec|execute|interpret|simulate|admits` over a listing type, or a top-level function named `execute|interpret|run|run_*|simulate*` in a `.py` or `.ml` file under `ftq_vm/` (tests and fixtures excluded). Each baseline line must begin with a role, and `record` must be `ftq_vm/ocaml/resource_vm.ml::interpret` alone.

What it enforces: a new function with one of those names under `ftq_vm/` fails until it has a line with a role. What it does not:

- A role is a word in a text file. Nothing checks that an `oracle` is not imported by a script that writes a paper report, or that no result is quoted from it.
- It does not see E3, `summary.py::summarize`, `differential/sweep.py::sweep`, or anything outside `ftq_vm/` (E7, E8).
- It has no role for the backend's actual state (legacy, another dialect).

## 7. Proposal

**Why the move was not done.** Counts for one oracle home, for example `ftq_vm/oracles/`:

| Item | Size |
|---|---|
| Import lines of `ftq_vm.sysprog` | 268 in 262 files; 59 under `FormalRV/Examples`, 1 in `ftq_vm/differential` (claimed), 1 in a script claimed by formalrv-45 |
| Command-line callers and documented commands | 4 callers (2 claimed); 32 lines in 16 Markdown files |
| Evidence JSON naming the old path | 66 files; all already stale by hash |
| Paper-folder files naming the path | none since 2026-10-11 (`FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery/phase0/V0_code_sites.py`, which re-checked cited lines of `ftq_vm/sysprog.py`, was deleted with the dated Cain–Xu reports) |
| Backend | 80 absolute import lines in 21 files, 9 CI lines, 5 Lean string paths (a Lean edit), 4 Lean comments |
| Tooling | `scripts/codemap/move.py` moves Lean modules only; there is no codemod for a Python module |

No live branch has pending edits to Python files under `ftq_vm/` today (checked against the five worktree branches; only `vm-skip-arm-case` touches `resource_vm.ml`). The risk is in files other sessions add later: with no shim allowed, any new `from ftq_vm.sysprog import` breaks at merge.

**Step A: name and enforce in place (Python and Markdown only, small).** This can be done on this branch as soon as the owner agrees.

1. Output says what it is. In `ftq_vm/sysprog.py::main` only, add `role: "oracle"` and `evaluator_of_record: "ftq_vm/ocaml/resource_vm.ml"` to the printed JSON and prefix the text line with `ORACLE`. The dictionary `execute()` returns is unchanged, so the 208 importers and the example evidence writers are unaffected. The four command-line callers read `status`, `code`, `message`, `peak_qubits` and `final_time_ns` only.
2. Entry point: add `python -m ftq_vm oracle-sysprog` as the documented spelling. Keep `run-sysprog` and the bare `F.sysprog` form until the two callers in formalrv-45's scripts are updated; then remove them.
3. Module docstrings state the role: `sysprog.py`, the five E3 modules, `backend/__init__.py`.
4. Documents: `ftq_vm/README.md`, `TEXT_SYSPROG.md`, the root `README.md:463-473`, `FormalRV/Examples/README.md:194`, `docs/codemap/areas.json`, and the status line of `docs/maintenance/DUPLICATION_INVENTORY_2026-10-10.md`.
5. Guard, each a baseline addition and so an owner decision:
   - a role `legacy` for the backend's three lines;
   - scan Python evaluators outside `ftq_vm/` (E7, E8) and `audit_*`/`summarize`/`sweep` entry points, with roles;
   - one enforced rule: a file that writes under `FormalRV/Audit/**` must not import an oracle module unless it also runs the evaluator of record. Today this fails for `audit_paper_surface_components.py` and `audit_ge2021_qec_input.py` (F5) and passes for `audit_cainxu_code_blocks.py`.

**Step B: the findings**, each in its owner's lane: F1 and F3 (source of the run time), F2 (column label), F5 (add the OCaml run), F7 and F8 (documents, part of step A).

**Step C: the move, in one quiet window.**
- `ftq_vm/sysprog.py`, `ownership.py`, `public_interface.py` to `ftq_vm/oracles/` with the module named `text_vm.py`. Reasons: the differential campaign already calls it "oracle (c)" (`docs/design/VM_DIFFERENTIAL_CAMPAIGN.md:110`), and `sysprog` names the format, not the role.
- `ftq_vm/backend/` and `ftq_vm/listings/` to `ftq_vm/legacy/`, not to `oracles/`, together with the five Lean emitter paths; or delete it if the owner retires `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md`. Section 4 of the duplication inventory already calls it the "legacy listing VM".
- One commit, written by a small Python codemod, announced to the sessions in `owners.json` first.

**Proposed status line for `DUPLICATION_INVENTORY_2026-10-10.md`** (not written): "Listing evaluators (2026-10-11): roles are in the guard's baseline (record 1, oracle 4). Not yet placed: `sysprog.py` has 262 importers and 66 evidence files name its path; `backend/` reads a retired dialect and is legacy, not an oracle. See the job-3 inventory for the Python figures quoted in paper reports."

## 8. `FormalRV/System/VM.lean` (noted only)

- 244 lines; imports `FormalRV.QEC.Kernel.Resource` and `FormalRV.Verifier.ProofGate`; in the default build.
- Imported directly by `FormalRV/System/Schedule.lean` and `FormalRV/System/PPMBridge.lean`. Through them: `System/Compile.lean`, `System/PPMListing.lean` (uses `traceOK` at `:382`) and `FormalRV/Audit/Vanilla/Resource/Logical/SystemBounds/Layers.lean`.
- A text search found no theorem that names `VM.admits` or `traceOK` together with the interpreters the proofs use (`QParamSpecSys.Execution.{Protocol,Lifetimes}.run`, `CallMemory.run`, `QEC.Kernel.ResourceKernel.run`), and no file under `FormalRV/QParamSpecSys`, `FormalRV/QEC` or `FormalRV/Compile` names `System.VM`. The files of `FormalRV/System/` mention `QParamSpecSys` in comments only.
- By the owner's rule it is therefore a model to be documented as such, unless a tie is added. That is a Lean change for later; nothing was touched.

## 9. Files in this folder

| File | Content |
|---|---|
| `sysprog_imports.txt`, `sysprog_importers.txt` | the 268 import lines and the 262 files |
| `py_vm_doc_refs.txt` | 242 non-Python lines that name the Python text VM |
| `py_mention_not_import.txt` | 109 Python files that read `.sysprog` without importing the text VM (E7, E8 and unrelated tools) |
| `backend_refs.txt` | 80 references to the backend from outside it |
| `evidence_sites.tsv` | the 67 evidence lines with path key and recorded hash |
| `guard_list_before.txt` | `check_one_semantics.py --list` on the untouched head |
| `tools/heads.py`, `tools/evidence_hashes.py` | the two read-only helpers that produced the lists |
| `tree/` | the worktree, branch `job3-oracles-20261011`, no commits beyond `c418ea18` |
