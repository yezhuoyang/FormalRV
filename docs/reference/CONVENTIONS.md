# Conventions

[Documentation guide](../README.md) · [Code map](../codemap/README.md) · [Glossary](GLOSSARY.md)

These rules apply to new and edited code. Older files are being brought in line folder by folder; when you
edit one, bring the part you touch in line.

## Layout

- **One subject per file, one subject family per folder.** A folder holds at most about 25 files of its own;
  more than that is split into subject subfolders (`Compile/Passes/Layout/`, `Compile/Passes/Ccz/`, ...).
  A file over about 1,500 lines is split at its section boundaries.
- **Find the home before writing.** `python3 scripts/codemap/codemap.py where "<subject>"` names the folder that
  already owns a subject. A general lemma lives in the module that defines its constants, not in the file that
  first needed it.
- **Layering.** Library folders (everything under `FormalRV/` except `Audit/` and `Examples/`) do not import
  `FormalRV.Audit.*` or `FormalRV.Examples.*`. A paper audit imports the library and its own folder, not another
  paper's folder: code two papers share moves to the library.
- **Moving a Lean module.** Use `python3 scripts/codemap/move.py <old-tab-new.tsv> --apply`: it moves the file
  and rewrites every import and every path that scripts, OCaml, CI and dune name.
- **Paper audits** have one layout, described in [`FormalRV/Audit/README.md`](../../FormalRV/Audit/README.md):
  authored and generated program stages at the root, `Semantic/` for meaning, `Resource/` for cost.

## Lean

| Item | Convention | Example |
|---|---|---|
| File | `UpperCamelCase.lean`; the module name is the path | `Compile/Passes/Layout/LayoutMain.lean` |
| Namespace of a new file | `FormalRV.` followed by its folder path | `FormalRV.Compile.Passes.Layout` |
| Theorem, lemma | `snake_case`, naming the statement | `layout_sound`, `lays_simK` |
| Definition, function | `lowerCamelCase` | `evalBody`, `cczPorts` |
| Structure, inductive, class | `UpperCamelCase` | `Encoding`, `VProg` |
| Hypothesis | `h` + what it states | `hdisj`, `hlen` |

- A definition or a lemma ported from SQIR keeps its SQIR name (`uc_eval`, `c_eval`, `pad_u`, `f_to_vec`,
  `basis_vector`), so that a reader can follow the Coq original. `FormalRV.SQIRPort` is the namespace of the
  ported statements in `QPE`, `QFT` and `Shor`.
- Every file starts (after its imports) with a module docstring: `/-! # Title` and one paragraph saying what the
  file proves or defines, its main declarations in backquotes, and which module consumes them.
- Every exported theorem has a docstring of one or two sentences stating it in words.
- A check that must keep holding is a theorem or a `#guard`, not a comment. `#verify_clean <name>` records that
  a result uses no `sorry` and only the standard axioms; `scripts/lean_checks/CheckAxioms.lean` checks the same
  of every theorem of a build target.
- `lake lint` runs the environment linters on the built library and must report nothing.
- Prefer one general lemma with instances over copies per paper or per example; `python3 scripts/check_duplication.py`
  fails on a new copy.

## OCaml

- Files are `snake_case.ml`, named after what they hold. Each file starts with one `(* ... *)` header: what the
  module does and its entry points.
- The layout of the text is ocamlformat's: `dune fmt --root compiler`, `dune fmt --root ftq_vm/ocaml`. CI refuses a file
  that `dune fmt` would change.
- A file holds one subject. It has at most 1,000 lines (Lean: 1,500); a stage that needs more is a folder with one
  file per step, as `compiler/lib/qec_to_sys/schedule/`. `ocaml compiler/tools/source_layout.ml` checks this in CI and
  names the files that are still longer.
- An OCaml definition has at most 150 lines. `ocaml compiler/tools/definition_length.ml` checks this in CI;
  `compiler/tools/long_definitions.txt` lists the longer ones, which must not grow. After a split, run it with
  `--lower`.
- `compiler/lib/<stage>/` holds the library, `compiler/bin/` the executables, `compiler/test/` the tests that
  `dune test` runs, and `compiler/tools/` the guards of the sources, generators and replays.
- `ftq_vm/ocaml/resource_vm.ml` and `ftq_vm/ocaml/symsum.ml` are pinned by hash in every stored VM verdict
  (`ftq_vm/ocaml/points`): editing either one, even a comment, invalidates every machine point until the VM runs
  again on all of them.
- Checkers, evaluators and guards are written in OCaml with dune tests. No new Python file is added
  (`docs/design/python_budget.txt` may only go down).

## Comments and documents

- A comment states what is true of the code now, in plain sentences. History belongs in the commit message.
- No decorations: no `★`/`⚠` banners, no capitals for emphasis, no `-- ====` rules.
- No agent or session names, prompts or hand-offs in code, comments or documents.
- Dates only where they identify a result: a dated report (`Reports/<NAME>_YYYY_MM_DD.md`) or the provenance
  of a figure.
- Explanations of program stages (`.prog`, `.qppm`, `.qec`, `.sysprog`) go in an adjacent Markdown file, never
  in `#` comments inside the stage.
- A README says what the folder holds, its entry points and how to check it. A plan, hand-off or status note is
  not committed; scratch work lives in `compiler/_scratch/` and is deleted when the work is installed.
