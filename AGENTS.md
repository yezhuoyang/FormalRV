# Conventions

Layout, naming, comment and document conventions are in `docs/reference/CONVENTIONS.md`; the folder map is in
the root `README.md` ("Repository layout").

# Code map: the shared knowledge base (owner rule, 2026-10-02)

No legacy code, no leftover temporary files and no duplicated code. Every agent uses the code map (`docs/codemap/README.md`) so that it knows what exists before it writes.

- Before creating a file, run `python3 scripts/codemap/codemap.py where "<what you are about to write>"` (MCP tool `codemap_where`). If a component already covers the subject, extend it or reuse its entry points; do not write a second copy.
- Before proving a lemma about shared definitions, search for it (`codemap.py search "<name or words>"`, `python3 scripts/check_duplicate_theorems.py --name <name>`). A general lemma lives in the module that defines its constants, not in the file that first needed it; import it from there. `docs/maintenance/REORGANIZATION_2026-10-28.md` lists the copies still to consolidate; `scripts/lean_checks/DuplicateStatements.lean` finds copies under different names.
- Before adding a definition or a lemma, and before committing it, run `python3 scripts/check_duplication.py` (about 20 s, no Lean build); it fails on a new copy, and adding a baseline line to make it pass is the owner's decision.
- Before moving, renaming or deleting anything, run `codemap.py status <path>` and `codemap.py dependents <path>`. Do not touch a path that another session claims in `docs/codemap/owners.json`. A file can be alive with no Lean importer: scripts, OCaml emitters, CI and audit runners name modules and paths as strings.
- When you start work on a path, add your claim to `docs/codemap/owners.json`; remove it when the work is installed and committed.
- A branch made before the reorganization of 2026-10-28 is brought up to date by "Bringing an older branch up to date" in `docs/maintenance/REORGANIZATION_2026-10-28.md` (moved modules, removed copies, conflicts).
- When you add a component, retire code or change what a directory is for, update `docs/codemap/areas.json` (purpose, status, entry points, where new code goes) in the same change. A superseded implementation is deleted or archived in the change that supersedes it, not left beside the new one.
- Do not add flat files to `FormalRV/Compile`, `FormalRV/QParamSpecSys` or `FormalRV/QParamSpecPPM`; new code goes in the subject subfolder that `codemap.py where` names.
- Scratch work lives in `compiler/_scratch/<topic>-<date>/` or the session scratchpad and is deleted by its owner when the work is installed. Private build directories (`compiler/_build_*`) are deleted the same way.
- Do not commit anything temporary, in this repository or in the paper's (ResourceVC). Temporary means scratch and probe files, run and queue logs, build outputs and private binaries, per-session reports, drafts, notes of work in progress, and by-products a worktree or a tool run leaves behind. Before each commit, read `git diff --cached --stat` and unstage any such file. A temporary file committed by mistake is deleted in the next commit. Evidence that a README or report cites, such as a validation log or a VM receipt, is not temporary.
- In this shared tree, stage and commit by explicit path (`git add <paths>`, `git commit -- <paths>`); never `git add -A` or `git commit -a`.

# Checkers and evaluators (owner rule, 2026-10-11)

- `ftq_vm/ocaml/resource_vm.ml` and `ftq_vm/ocaml/symsum.ml` are pinned by hash in every stored VM verdict; an edit to either, even to a comment, invalidates every machine point until the VM runs on all of them again.
- Anything that judges, checks or evaluates (the resource VM and its rules, listing evaluators, verdict and equivalence checkers, guards) is written in verifiable OCaml (`compiler/`, `ftq_vm/ocaml`, with dune tests). Do not add a Python check script, guard or evaluator, and do not extend an existing one.
- When a Python checker's rule matters, port it to OCaml and retire the Python one; it does not stay as an "oracle". Order of migration (trust path first: the Python VM's rules and tests, the span evaluators behind report figures, then the result-gating checkers, last the repository-hygiene guards): `docs/design/PYTHON_TO_OCAML_MIGRATION.md`.

# Program artifacts and paper audits

- Do not add `#` comments to `.prog`, `.qppm`, `.qec`, or `.sysprog` files. Put explanations, assumptions, diagnostics and provenance in adjacent Markdown/JSON reports or compiler output. Preserve explicit machine declarations and specifications as executable syntax.
- Keep paper audit programs faithful to the selected paper's actual code families and scale. Do not place surface-code stand-ins, toy workloads, draft copies or temporary compiler experiments in `FormalRV/Audit` under paper names. Missing implementations must remain explicit; do not replace them with a different code or a guessed full program.
- Reusable regression examples belong in `FormalRV/Examples`, compiler tests or VM tests. A passing component test is not a full-paper resource result.
- Paper audit folder roots contain only authored `.prog` sources, OCaml-generated `.qppm`/`.qec`/`.sysprog` artifacts, the `Resource` and `Semantic` directories, and the paper's guide `README.md`. Put proofs, reports, machine inputs and helper tools under the appropriate branch; categorize proofs by subject and update its Markdown index. Do not hand-edit generated program stages or create missing stages from surrogate implementations.
- A program stage under `FormalRV/` is a folder `NAME.<ext>/` holding a header `NAME.<ext>`, one `<gadget>.<ext>` and `<gadget>.spec.<ext>` per gadget, `main.<ext>`/`main.spec.<ext>` and the build list `sources`; its text is the listed files joined, byte-identical to the single file it replaces (`docs/design/PROGRAM_STAGE_FOLDERS.md`). Read program stages only through the shared readers (OCaml `Artifact_io.read_file`, Lean `FormalRV.ProgramSource.readText`/`program_str`, Python `scripts/program_sources.py` `read_program`/`iter_programs`), never with a raw file read or a suffix glob that would pick up member files.
- Preserve existing Lean declaration namespaces when reorganizing audit modules; update imports and source-file references instead. Run `python3 scripts/check_audit_layout.py` after changing the audit layout.
- Keep the repository root free of run logs, probe files and per-session JSON reports. Put disposable output in `compiler/_scratch` or an OS temporary directory. Put lasting documentation under `docs` and paper evidence in the appropriate Audit proof/report branch.
- Keep `README.md`, `AGENTS.md`, `MachineSpectable.md`, `LICENSE`, `CITATION.cff`, `CHANGELOG.md`, project configuration and the `FormalRV.lean` entry point at the root. Do not create temporary Lean modules inside production proof folders.
