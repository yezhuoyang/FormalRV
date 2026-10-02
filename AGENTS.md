# Code map: the shared knowledge base (owner rule, 2026-10-02)

No legacy code, no leftover temporary files and no duplicated code. Every agent uses the code map (`docs/codemap/README.md`) so that it knows what exists before it writes.

- Before creating a file, run `python scripts/codemap/codemap.py where "<what you are about to write>"` (MCP tool `codemap_where`). If a component already covers the subject, extend it or reuse its entry points; do not write a second copy.
- Before moving, renaming or deleting anything, run `codemap.py status <path>` and `codemap.py dependents <path>`. Do not touch a path that another session claims in `docs/codemap/owners.json`. A file can be alive with no Lean importer: scripts, OCaml emitters, CI and audit runners name modules and paths as strings.
- When you start work on a path, add your claim to `docs/codemap/owners.json`; remove it when the work is installed and committed.
- When you add a component, retire code or change what a directory is for, update `docs/codemap/areas.json` (purpose, status, entry points, where new code goes) in the same change. A superseded implementation is deleted or archived in the change that supersedes it, not left beside the new one.
- Do not add flat files to `FormalRV/Compile`, `FormalRV/QParamSpecSys` or `FormalRV/QParamSpecPPM`; new code goes in the subject subfolder that `codemap.py where` names.
- Scratch work lives in `compiler/_scratch/<topic>-<date>/` or the session scratchpad and is deleted by its owner when the work is installed. Private build directories (`compiler/_build_*`) are deleted the same way.
- In this shared tree, stage and commit by explicit path (`git add <paths>`, `git commit -- <paths>`); never `git add -A` or `git commit -a`.

# Program artifacts and paper audits

- Do not add `#` comments to `.prog`, `.qppm`, `.qec`, or `.sysprog` files. Put explanations, assumptions, diagnostics and provenance in adjacent Markdown/JSON reports or compiler output. Preserve explicit machine declarations and specifications as executable syntax.
- Keep paper audit programs faithful to the selected paper's actual code families and scale. Do not place surface-code stand-ins, toy workloads, draft copies or temporary compiler experiments in `FormalRV/Audit` under paper names. Missing implementations must remain explicit; do not replace them with a different code or a guessed full program.
- Reusable regression examples belong in `FormalRV/Examples`, compiler tests or VM tests. A passing component test is not a full-paper resource result.
- Paper audit folder roots contain only authored `.prog` sources, OCaml-generated `.qppm`/`.qec`/`.sysprog` artifacts, and the `Resource` and `Semantic` directories. Put proofs, reports, machine inputs and helper tools under the appropriate branch; categorize proofs by subject and update its Markdown index. Do not hand-edit generated program stages or create missing stages from surrogate implementations.
- A program stage under `FormalRV/` is a folder `NAME.<ext>/` holding a header `NAME.<ext>`, one `<gadget>.<ext>` and `<gadget>.spec.<ext>` per gadget, `main.<ext>`/`main.spec.<ext>` and the build list `sources`; its text is the listed files joined, byte-identical to the single file it replaces (`docs/design/PROGRAM_STAGE_FOLDERS.md`). Read program stages only through the shared readers (OCaml `Artifact_io.read_file`, Lean `FormalRV.ProgramSource.readText`/`program_str`, Python `scripts/program_sources.py` `read_program`/`iter_programs`), never with a raw file read or a suffix glob that would pick up member files.
- Preserve existing Lean declaration namespaces when reorganizing audit modules; update imports and source-file references instead. Run `python scripts/check_audit_layout.py` after changing the audit layout.
- Keep the repository root free of run logs, probe files and per-session JSON reports. Put disposable output in `compiler/_scratch` or an OS temporary directory. Put lasting documentation under `docs` and paper evidence in the appropriate Audit proof/report branch.
- Keep `README.md`, `AGENTS.md`, `MachineSpectable.md`, project configuration and the `FormalRV.lean` entry point at the root. Do not create temporary Lean modules inside production proof folders.
