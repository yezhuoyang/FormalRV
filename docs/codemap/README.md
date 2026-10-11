# Code map

[Project overview](../../README.md) · [Documentation guide](../README.md)

Find the existing implementation before changing it. This index connects each component to its purpose, entry points, dependents and active owner.

## Ask it

It is registered as the MCP server `formalrv-codemap` in `.mcp.json`; the same queries run from a shell.

| Question | MCP tool | Shell |
|---|---|---|
| Where does this new code belong, and what already does it? | `codemap_where` | `python scripts/codemap/codemap.py where "<what you are about to write>"` |
| What is this file, is it built, who imports or names it? | `codemap_module` | `... module <path or Lean module>` |
| What is in this directory? | `codemap_area` | `... area <dir>` |
| Is this legacy or a delete candidate, and is someone working on it? | `codemap_status` | `... status <path>` |
| What must change if I move, rename or delete this Lean file or directory? | `codemap_dependents` | `... dependents <path> [--all]` |
| Find a module, declaration, OCaml or Python source by words | `codemap_search` | `... search "<words>"` |
| Cleanup findings by verdict | `codemap_findings` | `... findings confirmed-safe` |
| Who has claimed which paths | `codemap_owners` | `... owners` |
| Index age and totals | `codemap_stats` | `... stats` |
| Curated entries that match nothing | `codemap_lint` | `... lint` |
| Which modules does no build target reach, and is the frozen list still true? | `codemap_lint` (status line) | `... outside` (exit 1 on a difference; `outside --prune` deletes stale lines) |
| Rebuild the index after files move | `codemap_refresh` | `... build` |

For example, `where "decoder readiness"` locates the existing component;
`dependents` checks who still uses it before a move. A map entry describes ownership
and structure, not a proof that the component builds or that a resource claim holds.

## Rules for agents

1. Before creating a file, run `where`. If a component already covers the subject, extend it or reuse its entry points.
2. Before a move, rename or delete, run `status` and `dependents`. A path with an owner in flight is not touched. "No finding" is not permission to delete.
3. A file can be alive without any Lean importer: scripts, OCaml emitters, CI and audit runners name modules and paths as strings. `dependents` lists them for Lean modules; the default `lake build` does not check them. For OCaml, Python and script files the index has no dependents data: search for the file name.
4. Check `git status` before working. An untracked file may be the only copy: snapshot it before any operation that could lose it.
5. When you start work on a path, add a line to `owners.json`; remove it when the work is installed.
6. When you move or retire code, update `areas.json` and `findings.json` in the same change, then run `build`.

## What is derived and what is curated

Derived, recomputed by `build` in 20 s to 2 min depending on machine load (a disposable SQLite file under `compiler/_scratch/codemap/`):

- every Lean module under `FormalRV/`: path, namespace, docstring, declarations, size, git state, modification date;
- the import graph, and whether a module is reachable from `FormalRV.lean` (the default `lake build` target);
- references from `scripts/`, `compiler/{lib,bin,test}`, `ftq_vm/` and `.github/` that name a module or its path;
- OCaml, Python, PowerShell and Lean script sources with their header comment.

Curated, hand-maintained in this folder:

- `areas.json`: components with `paths` (globs, braces allowed), `purpose`, `status` (`core`, `active`, `generated`, `example`, `legacy`, `scratch`, `unknown`), `entry_points` to reuse, and `add_here` (what new code belongs there). A component entry beats a layer entry, then the glob with the most literal text wins. In `paths`, `dir/*` matches direct children only; `dir/**` or a bare directory matches everything below.
- `findings.json`: legacy, duplicate and delete candidates. Each has the proposed `action`, the `evidence`, and a `verdict` from an independent check: `confirmed-safe`, `refuted-in-use`, `needs-owner`, `uncertain` or `unchecked`, with the references that were found.
- `outside_targets.txt`: the modules that neither `FormalRV.lean` nor `FormalRV/Targets/All.lean` imports, directly or through other modules (1,344 on 2026-10-10). The list may only shrink: `outside` fails on a module outside the targets that is not listed, and on a listed module that was deleted or is built now. It is computed from import lines with the same closure as the index, without building the index.
- `owners.json`: paths a live session has claimed, with the rule it asked for. Session names change when the sessions restart; a claim is identified by its `lane`. Names in use from 2026-10-05: formalrv-0e is now formalrv-33 (VM, Gidney2025), formalrv-46 is formalrv-44 (`.prog` to `.qppm`), formalrv-8e is formalrv-3e (CainXu2026), formalrv-71 is formalrv-39 (GE2021 gaps), formalrv-83 is formalrv-ee (cleanup, code map); formalrv-45 is formalrv-af (staged `.qec` to `.sysprog` compiler).

The first version of all three files was produced by the read-only inventory of 2026-10-02 (12 areas, each checked by a second agent that tried to refute it). The plan built on it is `docs/maintenance/REPO_CLEANUP_PLAN_2026-10-02.md`.

## Limits

- `in the default build` is computed from import lines; it does not say a module compiles.
- The `sorry` count is a text count after removing comments; nested block comments can still leak through.
- `.mcp.json` starts the server with a path relative to the repo root, so the client must be started there.
- Some curated entries describe their paths in prose and match no file (`lint` lists them); they are reachable by `search` and `findings` only.
- References are found by module name and by `FormalRV/.../X.lean` path. A script that builds a path from pieces (for example `ROOT / "FormalRV" / "QParamSpecSys" / (name + ".lean")`) is not detected.
- Findings are dated. Re-check a finding older than a few days before acting on it.
