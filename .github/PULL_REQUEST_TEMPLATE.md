<!-- One subject to a pull request.  See .github/CONTRIBUTING.md. -->

## What this changes

<!-- What is proved, checked or fixed, and why. -->

## How it was checked

<!-- The commands you ran and the lines of their output that matter. -->

- [ ] `lake build` of the modules or the paper target this touches
- [ ] `python3 scripts/check_duplication.py`
- [ ] `dune test` in `compiler/` (compiler changes), `dune runtest --root ftq_vm/ocaml` (VM changes)

## Statements and numbers

- [ ] No `sorry`, no new axiom; new results end in `#verify_clean`
- [ ] No theorem statement, stored verdict or published number changes, or the change is listed here:
