# Feature closure: paper-level verification on two computers (2 November 2026)

[Documentation guide](../README.md) · [Feature closure ledger](FEATURE_CLOSURE_2026-11-01.md) · [Code map](../codemap/README.md)

The feature work of [`FEATURE_CLOSURE_2026-11-01.md`](FEATURE_CLOSURE_2026-11-01.md) is merged on the branch `closure/missing-features`. Owner decision (2 November 2026): the paper-level verification is split between two computers, and the two lanes coordinate through GitHub. The coordination issue is [#27](https://github.com/yezhuoyang/FormalRV/issues/27); shared problems get issues labelled `closure-shared`, VM changes and findings `closure-vm`.

| Lane | Branch | Papers | Claimed paths (`docs/codemap/owners.json`) |
|---|---|---|---|
| mac | `closure/verify-mac` | Gidney2025 (with Gidney2025Fixed), Jacinto2026, Zhou2025 | `FormalRV/Audit/{Gidney2025,Gidney2025Fixed,Jacinto2026,Zhou2025}/**` |
| big | `closure/verify-big` | GidneyEkera2021 (with GidneyEkera2021Fixed), CainXu2026, Beverland2022, Pinnacle | `FormalRV/Audit/{GidneyEkera2021,GidneyEkera2021Fixed,CainXu2026,Beverland2022,Pinnacle}/**` |

Each lane works on its branch, off `closure/missing-features`. It edits its own papers' paths freely. Each lane's own figures go in this file's lane section and in the ledger's rows for its papers.

## Shared code

Shared code is everything outside the claimed audit folders: `compiler/`, `ftq_vm/`, `scripts/`, the shared Lean library (`FormalRV/` outside `FormalRV/Audit/<paper>/`), `docs/design/`, `docs/codemap/`.

- **A bug or soundness problem in shared code:** open a GitHub issue with the label `closure-shared`, a minimal reproducer (listing, command, verdict) and the papers it affects, before or with the fix.
- **A shared fix:** a small commit on `closure/missing-features` that touches only the shared paths it needs. Rebase it on the branch's tip, run the suites, push, and link the commit in the issue. Every lane merges `closure/missing-features` into its branch at the start of each work session and whenever an issue announces a fix (`git fetch origin && git merge origin/closure/missing-features`).
- **Contested shared changes:** one lane changes a shared module at a time. Say in the issue which module you are changing before you start; the other lane waits for the push or works around it.
- **Opt-in:** every shared change stays opt-in, or byte-identical with its options off on both lanes' fixtures. A change that alters an existing figure is announced in its issue with the figures it moves.

## The VM

`ftq_vm/ocaml/resource_vm.ml` and `symsum.ml` are pinned by hash in every stored verdict. Any edit invalidates every stored verdict on both lanes.

- **Who may edit:** a VM edit needs the owner's approval and an independent adversarial review (`docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`).
- **How:** it is done by one lane only, after the claim is posted in the coordination issue. It lands on `closure/missing-features` as one commit that names the new sha1.
- **A false refusal or a soundness hole found in the VM:** post it as a `closure-shared` issue with the listing. It is not patched locally.

The VM of record for this verification is sha1 `0a2ebfccca6ce1ba6c003243cfd32fbfb0c2bd3b` (`symsum.ml` `0ef7819a…`), from 8 November 2026: `3e1d8ee4` plus the summary caches that change no verdict, the statuses INCONCLUSIVE (exit 3) and VM_FAILURE (exit 4), and the local work limits in the direct mode (owner's approval of 8 November 2026; `docs/design/VM_NEUTRAL_CACHE.md`). Every stored verdict on `3e1d8ee4` is superseded and is rerun on it once. Before it, `3e1d8ee4511dff742038a4811732b26bf325c0c4` (6 November 2026: `070b95d3` plus the source-record order rule of #37 and the step-trip placement of #34 (owner's approval and decisions of 4 November 2026; thirteen independent adversarial reviews; `docs/design/VM_SOURCE_RECORD_ORDER.md`, `docs/design/VM_STEP_TRIP_PLACEMENT.md`). Before that, `070b95d3` (3 November 2026: `4323ff7e` plus the #28 fix, `docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`).

## Stored verdicts

Each lane reruns the stored machine points of its own papers on the VM of record, with `ftq_vm/ocaml/points` `point_folder verify --rerun`. The 73 GidneyEkera2021 Sensitivity points hold no listing; on `main` too, `scripts/check_audit_layout.py` fails on exactly these. They belong to lane big.

## Ledger

- **Rows:** each lane updates only its papers' rows in `FEATURE_CLOSURE_2026-11-01.md`.
- **Totals:** recomputed by whichever lane merges last, after both lanes' rows are in.
- **Conflicts** in the ledger are resolved by keeping both lanes' rows.

## Lane mac

Paper-level results of Gidney2025, Jacinto2026 and Zhou2025 go here.

## Lane big

Paper-level results of GidneyEkera2021, CainXu2026, Beverland2022 and Pinnacle go here.
