# Contributing to FormalRV

[FormalRV](../README.md) · [Conventions](../docs/reference/CONVENTIONS.md) · [Code map](../docs/codemap/README.md) · [Repository rules](../AGENTS.md) · [Security](SECURITY.md) · [Code of conduct](CODE_OF_CONDUCT.md)

A change is accepted because it checks, not because of who wrote it. The Lean kernel decides whether a proof
holds, the resource VM decides whether a schedule fits its machine, and CI runs both. The same rules hold for
people and for AI agents; an agent also follows [AGENTS.md](../AGENTS.md).

## What to contribute

| Contribution | Where it starts |
|---|---|
| A paper audit: a published estimate as one program, compiled through the four layers and replayed by the VM | [Paper audits](../FormalRV/Audit/README.md), "Layout of an audit" |
| A proof that closes a premise an audit names, or the soundness of a compiler pass | the audit's `README.md`; [Compile](../FormalRV/Compile/README.md), [Descent](../FormalRV/Descent/README.md) |
| A compiler pass or optimisation, with the statement it preserves | [compiler/](../compiler/README.md) |
| A program the VM or the proof gate accepts and should reject | [SECURITY.md](SECURITY.md) |
| An example, a tutorial fix, documentation | [Examples](../FormalRV/Examples/README.md), [docs/](../docs/README.md) |

Open an issue before a large change, so that the design is agreed before the proof is written.

## Set up

A change needs the tools of the areas it touches. From the repository root:

| Area | Tools | Set up |
|---|---|---|
| every change | Python 3.10 or later | `pip install pre-commit && pre-commit install`: formatters and linters run at each commit |
| [compiler/](../compiler/README.md), [ftq_vm/](../ftq_vm/README.md) | OCaml 5.3 with Dune 3, Zarith and Yojson; [elan](https://github.com/leanprover/elan) | `sh compiler/normaliser/build.sh`, the verified normaliser that the compiler calls, without Mathlib; then `dune build --root compiler`; the formatter: `opam install ocamlformat.0.27.0` |
| [python/](../python/README.md) | the compiler above | `dune build --root ftq_vm/ocaml && bash python/bundle_programs.sh`, then `pip install -e "python[dev,notebook]"` |
| [FormalRV/](../docs/reference/ARCHITECTURE.md) | Lean, as [lean-toolchain](../lean-toolchain) pins it | `lake exe cache get`, the build of Mathlib; then `lake build`, the core library |
| the large listings of the paper audits | Git LFS | `git lfs pull` |

## Before you write

1. Ask the code map where the subject lives: `python3 scripts/codemap/codemap.py where "<subject>"`. If a
   component already covers it, extend that component. A general lemma goes in the module that defines its
   constants.
2. Read the [conventions](../docs/reference/CONVENTIONS.md): names, file layout, docstrings, comments.
3. Keep one subject to a pull request.

## What must hold

- **No `sorry` and no new axiom.** A result is recorded with `#verify_clean <name>`
  ([Verifier](../FormalRV/Verifier/README.md)), which fails the build unless the proof rests on `propext`,
  `Classical.choice` and `Quot.sound` only. What a theorem assumes is written as a hypothesis in its statement.
- **A number comes from a check.** A qubit count or a run time in a README or a report is the output of a Lean
  theorem or of a stored VM verdict, with the command that reproduces it. A change that moves a number runs
  the VM again.
- **Checkers are OCaml.** Anything that judges a program or a result (VM rules, evaluators, guards) is OCaml
  with dune tests, not Python.
- **Program stages are generated.** A `.prog` file is authored; `.qppm`, `.qec` and `.sysprog` stages are
  compiler output and are not edited by hand. No `#` comments in any of the four.
- **Two VM files are pinned.** `ftq_vm/ocaml/resource_vm.ml` and `ftq_vm/ocaml/symsum.ml` are hashed into every
  stored verdict. An edit to either one, even to a comment, needs every machine point to be run again, so it
  is agreed in an issue first.

## Tests

A change comes with a test that fails without it. The tests of each area:

| After a change to | Run | Where a new test goes |
|---|---|---|
| the compiler | `dune test --root compiler`, or one layer: `dune build --root compiler @test/qppm_to_qec/runtest` | `compiler/test/<folder>/` for `compiler/lib/<folder>/`; a program that was compiled wrongly also goes to `python/tests/programs/` |
| the language, a pass or the scheduler | also random programs: `dune exec --root compiler test/fuzz/fuzz.exe -- --count 2000` | the smallest failing program, as above |
| the VM | `dune runtest --root ftq_vm/ocaml` | `ftq_vm/ocaml/test/` |
| the Python package | `pytest python/tests -n auto`; the pages in a browser: `pytest python/tests -m browser` | `python/tests/` |
| the documentation site | `sphinx-build -W python/docs site`; then in a browser: `FORMALRV_SITE=site pytest python/tests/test_site.py` | an example is a cell that the build runs |
| a reader, or a rule that the compiler has in OCaml and in Lean | [CheckRandomPrograms](../scripts/lean_checks/CheckRandomPrograms.lean): both write the same `.qppm` | |
| Lean | `lake build <module>`, or the paper you touched: `lake build FormalRV.Targets.<Paper>` | next to the definition, or `FormalRVTest/` for a check |
| many Lean modules | `lake build FormalRV.Targets.All`, then `lake lint` (0 findings) | |
| a headline theorem | its statement in [FormalRVChallenge](../FormalRVChallenge/README.md), then `lake comparator --config <its file>` on Linux | |
| a Lean definition or lemma | `python3 scripts/check_duplication.py` (a minute, no Lean build) | |
| any OCaml file | `dune fmt --root compiler`, `dune fmt --root ftq_vm/ocaml`: they write the layout that CI expects | |
| imports across folders | `ocaml compiler/tools/import_rules.ml` | |
| a file that grows, or a new folder of tests | `ocaml compiler/tools/source_layout.ml` | |
| a long OCaml function | `ocaml compiler/tools/definition_length.ml`; after a split, with `--lower` | |
| the layout of an audit | `python3 scripts/check_audit_layout.py` | |

## Pull requests

- `main` changes through pull requests only. [CI](workflows/ci.yml) runs the style checks and the tests of every area
  that the change touches, on Linux, macOS and Windows; the job `gate` is green when all of them are, and a pull request
  is merged only then.
- Branch from `main`. Stage files by path and read `git diff --cached --stat` before each commit: no scratch
  files, logs or build output.
- The first line of a commit message names the area and the change (`Compile/Passes/Link: the two meanings of
  a .qppm program agree`). The body says why. History belongs there, not in comments.
- A change that a user notices (a renamed theorem or option, a new tool, a number) adds a line to
  [CHANGELOG.md](../CHANGELOG.md) under "Unreleased".
- Say in the description what the change proves or checks, and paste the output of the checks you ran.
- A change to the trust base listed in [CODEOWNERS](CODEOWNERS) (the proof gate, the VM's pinned files, the
  CI workflows and guards) is reviewed by a maintainer who did not write it.

## Licence

FormalRV is under the [MIT licence](../LICENSE). A contribution is offered under the same licence.
