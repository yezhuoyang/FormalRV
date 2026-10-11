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
| `ftq_vm/test_*.py` (146 of 169 exercise only the Python VM) | 169 → 124 | 15,369 | 1, first wave 2026-10-11 |
| `FormalRV/Audit/CainXu2026/` (span evaluators, generators, runners) | 93 | 13,073 | 1 (evaluators), 2–3 (rest) |
| `scripts/validation/` | 35 | 11,427 | 2 |
| `FormalRV/Examples/` (per-example drivers and case builders) | 82 | 8,792 | 1 with the tests they feed |
| `scripts/checks/` (guards, the equivalence and stale-build checkers) | 26 | 6,747 | 2–3 |
| `FormalRV/Audit/GidneyEkera2021/` (span evaluators, gap-study tools) | 28 | 4,538 | 1 (evaluators), 2–3 (rest) |
| `ftq_vm/*.py` (the text VM `sysprog.py`, analyses, audit runners) | 33 | 4,413 | 1 |
| `scripts/*.py` (runners, `program_sources.py`, the duplication runner) | 17 | 3,642 | 2–3 |
| `scripts/machine_admission/` (the static admission calculator) | 3 | 2,711 | 1 |
| `scripts/vm_audits/` | 37 | 2,530 | 2 |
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

## The test modules that remain (2026-10-11)

124 of 169. What each group waits for:

- 27 fully ported modules that nothing else names, with a case where the two VMs disagree. They
  are the tests of rules the OCaml VM does not refuse yet (finding S9: routes, decode and write
  before a read, pending syndrome, lower bounds, the guard rules) or refuses differently by
  decision (call storage). Each goes when its rule is enforced or settled, and the README that
  quotes it is rewritten then.
- 31 fully ported modules that an audit driver (`ftq_vm/audit.py`, `scripts/vm_audits`,
  `FormalRV/Examples/*/audit*.py`) or another test still imports or runs. They go with those
  drivers.
- 42 modules with a test that makes no VM call (it checks the output of a Python analysis:
  guard paths, potential SSA, decode responses, machine sensitivity) or a call that was not
  compared (changed in memory, other arguments). They go with the analyses.
- 24 modules that were not part of the comparison: they run the OCaml VM through
  `ftq_vm/symbolic.py` (those cases are OCaml VM runs already and move to the dune test as they
  are), build the compiler, or test other Python modules.
