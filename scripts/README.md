# Scripts: repository guards, generators and hand-run checks

[FormalRV](../README.md) · [Conventions](../docs/reference/CONVENTIONS.md) · [Documentation guide](../docs/README.md)

The code map, the text guards that CI runs, the generators of a few tracked files, hand-run checks and Lean
scripts that print or check one pipeline stage. Run everything from the repository root; the Python scripts
need Python 3.10 or later.

Python is leaving the repository. No new Python file is added and no existing checker, guard or evaluator is
extended: a check that matters is written in OCaml (`compiler/` or `ftq_vm/ocaml`, with dune tests) and the
Python one is deleted. The order of the port is in the
[evaluator inventory](../docs/maintenance/EVALUATOR_INVENTORY_2026-10-11.md), the rules in the
[migration plan](../docs/design/PYTHON_TO_OCAML_MIGRATION.md). CI fails when the tree has more tracked `.py`
files than [`docs/design/python_budget.txt`](../docs/design/python_budget.txt), and that number only goes down.

## Code map

[`codemap/`](codemap) holds the index that every change starts from ([guide](../docs/codemap/README.md)).

| Script | Use |
|---|---|
| `codemap/codemap.py` | `where "<subject>"` (where new code belongs), `module`, `area`, `search`, `status`, `dependents`, `findings`, `owners`, `outside`, `build` (rebuild the index) |
| `codemap/mcp_server.py` | The same queries as the MCP server `formalrv-codemap` (registered in `.mcp.json`) |
| `codemap/move.py` | Move Lean modules and rewrite every import and every path that scripts, OCaml, CI and dune name |
| `codemap/record_build.py` | Record the failing modules of a `lake build` log in `docs/codemap/known_failures.tsv` |

## Run by CI

| Script | Workflow job | Check |
|---|---|---|
| `check_duplication.py` | `duplication-guards` | Every duplication ratchet, about 20 s, no Lean build: `checks/check_one_syntax_per_layer.py`, `checks/check_one_grammar.py`, `checks/check_semantics_rails.py`, `checks/check_one_semantics.py`, `checks/check_spec_one_home.py`, `check_duplicate_theorems.py --check` and `codemap/codemap.py outside`. A guard fails on a new copy and on a baseline entry that is gone; `checks/ratchet.py` is their shared code, the baselines sit beside them |
| `checks/check_layering.py` | `text-guards` | Import boundaries: `QEC` imports no `System`, `Shor` or `Audit` (R1, R2); `Resource` imports only leaf IRs (R3); the contract tiers (R10, R11, see [Contract](../FormalRV/Contract/README.md)) |
| `checks/check_system_ledger.py` | `text-guards` | Every module under `FormalRV/System/` is in the audited closure or on `checks/system_ledger.tsv` |
| `checks/check_prog_sole_source.py` | `text-guards` | The parametric programs are defined only by their `.prog` files, never by a Lean term |
| `checks/ProbeG25OnePrimeAdmissible.py --top` | `text-guards` | The anti-vacuity witness of `spec gidney2025` satisfies every conjunct of its block |
| `build/build_hoare.py` | `build` | Clears the build traces of the `.prog` binding modules, which `lake` does not track, so they are elaborated again; uses `build/affected_build.py` for the import closure |
| `lean_checks/CheckExampleSysSpecs.lean` | `build` | Every `.sysprog` under `FormalRV/Examples` declares machine capacities and a resource specification for the program and each gadget, read by the Lean readers |
| `generators/gen_docs.py` | `docs.yml` | The API documentation site, from the `.lean` sources without a build |

The workflows are in `.github/workflows/`. The duplication and text guards run on every push and pull
request; the `build` job runs on pull requests and when started by hand.

## Run by hand

| Script | Use |
|---|---|
| `check_audit_layout.py` | The paper-audit layout and its machine points, judged by the OCaml tool `point_folder` (`ftq_vm/ocaml/points`); run after changing an audit folder |
| `check_duplicate_theorems.py --name <name>` | Is a lemma of this name already proved; run before proving one |
| `lean_checks/DuplicateStatements.lean` | Theorems with the same elaborated statement under different names |
| `program_sources.py` | Split a program stage into its folder and join it back; the Python reader of program stages |
| `regenerate_paper_listings.py` | Compile fresh paper `.sysprog` listings with the current compiler (a candidate, not a result) |
| `checks/check_perf_equivalence.py` | Same verdicts and listings before and after a VM or compiler speed change |
| `checks/invalidate_stale_program_reads.py` | Lean modules whose build is older than a program file they read |
| `artifact_checks/` | Every expression of a stage artifact is canonical; a `codes:` catalog is valid over GF(2) |
| `validation/check_qec_resource_model.py` | The large-matrix half of `FormalRV/QParamQEC/ResourceModel.lean` |
| `machine_admission/` | Static admission of a machine point (`admission.py`) and the schedule's span (`span_expr.py`), with tests on toy fixtures |
| `vm_audits/` | Paper-input audits that the Python tests in `ftq_vm/` import |
| [`cliffordt/`](cliffordt/README.md), [`noise/`](noise/README.md) | Clifford+T word certificates and their independent checks; the logical-noise counts of a `.qppm` |
| `download_arxiv_latex_sources.sh` | Fetch the audited papers' arXiv sources into `Library/`, which is not tracked |

## Generators of tracked files

| Script | Writes |
|---|---|
| `generators/gen_clifford_t_words.py` | `compiler/lib/qppm_to_qec/clifford_t_words.ml`, from `FormalRV/Descent/Passes/CliffordT/CliffordTCerts.lean` |
| `cliffordt/gencerts.py` | The Lean word certificates `CliffordTCerts.lean` |
| `generators/gen_lp24_orbit_basis.py` | `FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean`, from `generators/lp24_orbit_zseeds.json` |
| `validation/find_logicals.py` | Logical bases of CSS codes as Lean import files (`QEC/Codes/LiftedProduct/*BasisImport.lean`), from the matrices `emitters/DumpCodeMatrices.lean` prints |
| `generators/gen_rsa2048_witness.py` | `FormalRV/Shor/Witness/RSA2048.lean` |
| `generators/make_yoked_code.py` | A yoked surface-code catalog (`.qec`) |
| `emitters/print_qec_program.lean` | `docs/QEC_PROGRAM.pp.txt` |
| `emitters/export_frame_traversal.lean` | `FormalRV/Examples/FrameTraversal/*.sysprog` |

## Lean scripts

`lean_checks/` and `emitters/` are run with `lake env lean --run <file>`, or `lake env lean <file>` for one
that only elaborates; each file's header gives its exact command.

## Check

```sh
python3 scripts/check_duplication.py
python3 scripts/checks/check_layering.py
python3 scripts/machine_admission/tests/test_admission.py
```
