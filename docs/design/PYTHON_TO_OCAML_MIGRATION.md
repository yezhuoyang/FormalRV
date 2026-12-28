# From Python to OCaml

[Documentation guide](../README.md) · [Scripts](../../scripts/README.md) · [Resource VM](../../ftq_vm/README.md)

Everything that judges, checks or evaluates a program is written in OCaml, where it can be verified, or in Lean.
The Python that remains is older and is replaced step by step.

## Rules

- No new Python checker, guard or evaluator, and no extension of an existing one.
- A Python tool is replaced by OCaml with dune tests (`compiler/`, `ftq_vm/ocaml`) and deleted in the same change
  or the next. It does not stay as a second opinion or a fallback.
- Before a Python tool is deleted, its replacement gives the same answers on the stored corpus and on generated
  cases. A disagreement is a finding to settle, not a behaviour to copy.
- A rule that moves into the resource VM changes what the VM admits. It needs an attempt by someone else to break
  it, a corpus whose verdicts change only where intended, and a new run of the paper listings.
- The published package in [`python/`](../../python/README.md) is not a checker: it records a program, runs the OCaml
  programs and Lean, and shows their answers. The rules here are about everything else.
- `python_budget.txt` holds the number of tracked `.py` files outside `python/`. CI fails when the repository has more, and a change
  that deletes some lowers the number.

## Order

1. **What judges a listing.** The rules that only the Python VM checks
   ([list](../maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md)), then its tests, which become cases of the dune
   suite, then `ftq_vm/sysprog.py` and the analyses built on it.
2. **What accepts a result.** `scripts/checks/check_perf_equivalence.py`,
   `scripts/checks/invalidate_stale_program_reads.py`, `ftq_vm/differential`, `scripts/vm_audits` and
   `scripts/validation`.
3. **Repository tools.** The duplication and layout guards, the code map, `scripts/program_sources.py`, generators.

## What remains

| Folder | Files | Goes with |
|---|---:|---|
| `ftq_vm/` | 84 | the Python VM and its tests |
| `ftq_vm/differential/` | 9 | the Python VM, which is one side of the comparison |
| `scripts/vm_audits/` | 9 | modules that the tests of the Python VM import |
| `scripts/machine_admission/` | 3 | the static calculator of machine capacities |
| `scripts/checks/`, `scripts/*.py`, `scripts/codemap/`, `scripts/build/` | 23 | the repository guards and tools |
| `scripts/generators/`, `cliffordt/`, `noise/`, `artifact_checks/`, `validation/` | 15 | their generated files or the checks they repeat |
| `FormalRV/Audit/`, `compiler/examples/` | 10 | tools of three audits and one example |

A Python VM test that only compares verdicts is already a case of
[`ftq_vm/ocaml/test/cases`](../../ftq_vm/ocaml/test/cases) (2,281 cases). The tests that remain also check the
output of a Python analysis, or import a module that does.
