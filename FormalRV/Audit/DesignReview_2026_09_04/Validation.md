# Validation record

This review inspected the working tree, including extensive pre-existing uncommitted changes.
The only review-authored repository files are under `FormalRV/Audit/DesignReview_2026_09_04`.
No Lean definitions/proofs, OCaml source, program/spec artifacts, or existing configuration were
edited. Building the compiler and using Lean tooling can populate their ordinary build caches.

## Performed

| Check | Result and evidence |
|---|---|
| Lean skill and project configuration read | Lean/mathlib pinned to 4.29.1; root is the parent of the user-supplied Lean source directory |
| Source/import census | `inventory.py` → `Inventory.json`; 1,133 Lean files and 526,221 physical lines, including root umbrella |
| Existing guard scripts | `run_checks.py` → `Checks.json`; complete output in one `.log` per script |
| Claims cross-check | Existing script fails on 11 unresolved references; logged |
| OCaml build | `dune build` succeeds with the installed opam OCaml 4.14.1 on PATH |
| OCaml existing selftests | All printed controls pass; see `Compiler.md` |
| OCaml golden comparison | All 22 current corpus files byte-identical, zero refused; does not prove semantic equivalence |
| OCaml error status | Mixed valid/missing-input check prints a refusal but exits zero |
| OCaml targeted probes | Real rebuilt library loaded in memory; declaration-order count, integer overflow/wire equality, generic scratch allocation, code option and duplicate program behavior reproduced; snippets/results in `Compiler.md` |
| Lean LSP setup | `Verifier/DepGate.lean` diagnostics complete successfully, including its existing controls |
| QEC resource reader/checker | Standalone Lean snippet succeeds with malformed/multiline/duplicate/unknown claims; exact snippet in `LeanProbes.txt` |
| Syntactic dependency gate | Standalone Lean snippet passes despite an irrelevant proof argument; `LeanProbes.txt` |
| PPM resource validation | Malformed-present expression evaluates to absent while key presence is reported and the checker succeeds; `ProofArchitecture.md`, P06 |
| PPM dropped rotation | Nonempty `ppmRot` lowers to zero events with zero refusal count and accepts zero resource claims; `ProofArchitecture.md`, P20 |
| External-input build freshness | Isolated temporary Lake fixture: initial build succeeds, external-input-only edit leaves build green, direct elaboration rejects; `FreshnessProbe.json` |
| Vanilla domain witness | Source clauses and child-call arithmetic checked independently at N=4; not a Lean-certified counterexample to the whole algorithm; `ExamplesAndClaims.md`, finding 3 |

Four of the eight existing Python guards fail: closure, claims, system ledger, and semantics rails.
Layering exits zero with 54 warnings. The duplicate checker is advisory and exits zero despite its
71 identical-statement candidate groups. These results describe current scripts against current
source; some failures are stale migration policy rather than a defect in the mathematics.

The first standalone Lean run needed a project path established by a file diagnostic call; it
then succeeded. The first isolated freshness fixture had a macro-hygiene naming mistake and failed
before testing caching. The corrected fixture uses an explicit identifier and disables automatic
implicit parameters; the recorded final experiment establishes the cache behavior described above.
These exploratory harness failures were not reported as project defects.

## Limits

- No full clean Lean rebuild or exhaustive theorem-axiom census was performed. The source is large
  and in active migration; this review prioritizes interface evidence and small discriminating checks.
- LSP standalone snippets import available compiled dependencies. Their behavior was compared with
  the corresponding source definitions, but the entire dependency graph was not rebuilt for them.
- `#eval`, `#guard`, OCaml execution, and Python scans are tests/inspection evidence, not new
  kernel-checked end-to-end theorems. The reports label source-only issues separately.
- The freshness reproduction uses an isolated fixture with the same toolchain and IO pattern;
  FormalRV's source bindings were not deliberately corrupted for this review.
- The generic controlled-CCX and very large integer cases demonstrate interface defects, not a
  finding that the specific shipped RSA instance exercises those exact inputs.
- Existing audit allegations were rechecked when used. Several prior example-pipeline issues are
  already repaired; `ExamplesAndClaims.md` records those repairs explicitly.
- Reports overlap intentionally: specialist notes hold detail; `Architecture.md` groups the root
  causes. Their finding counts must not be summed as distinct bugs.
- Physical noise assumptions, decoder behavior, and the cited resource papers were not independently
  re-researched here. This review is based on the local project rather than external literature.

## Re-run

From `C:/Users/yezhu/Documents/FormalRV`:

```powershell
python FormalRV/Audit/DesignReview_2026_09_04/inventory.py
python FormalRV/Audit/DesignReview_2026_09_04/run_checks.py
python FormalRV/Audit/DesignReview_2026_09_04/freshness_probe.py
```

These helpers write only their review outputs; the freshness probe also creates an isolated
temporary project. Specialist notes preserve their compiler/Lean probe instructions. Check source
and configuration identities again before treating a later result as the same snapshot.
