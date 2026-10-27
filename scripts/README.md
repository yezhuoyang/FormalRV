# Scripts

[Project overview](../README.md) · [Conventions](../docs/reference/CONVENTIONS.md) · [Code map](../docs/codemap/README.md)

Repository guards, generators of tracked data and a few hand-run Lean checks. Checkers and evaluators are
being ported to OCaml ([migration plan](../docs/design/PYTHON_TO_OCAML_MIGRATION.md)); no new Python file is
added, and `docs/design/python_budget.txt` may only go down. The scripts need Python ≥ 3.10 and run from the
repository root.

## Run by CI

| Script | Check |
|---|---|
| `check_duplication.py` | All duplication guards (one syntax, grammar and semantics per language, one home per concept, duplicate lemmas, modules outside every build target), about 20 s, no Lean build; the guards are in `checks/`, their baselines beside them |
| `checks/check_layering.py`, `check_system_ledger.py`, `check_prog_sole_source.py`, `ProbeG25OnePrimeAdmissible.py` | Text guards of the Lean job |
| `build/build_hoare.py` | Which `.prog` binding modules must be re-elaborated (`lake` does not track the program files they read) |
| `generators/gen_docs.py` | The documentation site |

## Run by hand

| Script | Use |
|---|---|
| `check_audit_layout.py` | The paper-audit layout and its machine points (through `ftq_vm/ocaml/points`); run after changing an audit folder |
| `program_sources.py` | Read, split and join program-stage folders (the Python twin of OCaml `Artifact_io`) |
| `regenerate_paper_listings.py` | Compile fresh paper listings with today's compiler (a candidate, not a result) |
| `codemap/` | The code map: `codemap.py where / module / dependents / search`, `move.py` to move Lean modules with every reference, `mcp_server.py` for MCP clients |
| `checks/check_perf_equivalence.py` | Verdict equivalence of a VM or compiler speed change |
| `checks/invalidate_stale_program_reads.py` | Remove the build of a Lean module older than a program file it reads |
| `machine_admission/` | The admission calculator for a machine and a listing, with its test fixtures |
| `artifact_checks/`, `validation/` | Canonical text of stage artifacts; GF(2) checks of code catalogs and the QEC resource model |
| `cliffordt/`, `noise/` | Clifford+T certificates and noise counts, with their own READMEs |
| `vm_audits/` | Paper-input audits that the Python VM tests in `ftq_vm/` import |

## Generators of tracked files

| Script | Writes |
|---|---|
| `generators/gen_clifford_t_words.py` | `compiler/lib/qppm_to_qec/clifford_t_words.ml` from the Lean certificates |
| `generators/gen_lp24_orbit_basis.py` | `FormalRV/QEC/Codes/LiftedProduct/LP24BasisImport.lean` |
| `generators/gen_rsa2048_witness.py` | `FormalRV/Shor/Witness/RSA2048.lean` |
| `generators/make_yoked_code.py` | A yoked surface-code catalog (`.qec`) |

## Lean scripts

`lean_checks/` and `emitters/` are run with `lake env lean --run <file>` (or `lake env lean <file>` for a check
that elaborates). `lean_checks/CheckExampleSysSpecs.lean` is a CI step; the others check or print one
pipeline stage and are named in the module docstrings they serve.
