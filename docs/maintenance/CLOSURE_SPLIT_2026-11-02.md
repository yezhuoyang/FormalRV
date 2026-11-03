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

The VM of record for this verification is sha1 `4323ff7eb52d84fd59a0d03011f62d9711e5bb06` (`symsum.ml` `0ef7819a…`).

## Stored verdicts

Each lane reruns the stored machine points of its own papers on the VM of record, with `ftq_vm/ocaml/points` `point_folder verify --rerun`. The 73 GidneyEkera2021 Sensitivity points hold no listing; on `main` too, `scripts/check_audit_layout.py` fails on exactly these. They belong to lane big.

## Ledger

- **Rows:** each lane updates only its papers' rows in `FEATURE_CLOSURE_2026-11-01.md`.
- **Totals:** recomputed by whichever lane merges last, after both lanes' rows are in.
- **Conflicts** in the ledger are resolved by keeping both lanes' rows.

## Lane mac

Paper-level results of Gidney2025, Jacinto2026 and Zhou2025 go here.

### Zhou2025 (2 November 2026)

- **Stored verdict:** the VM of record (`4323ff7e`) refuses the stored paper point. Its stored verdict, from VM `0919f047`, is `RESOURCE_VALIDATED` at 378,129,354,174,176,400 ns.
  - The refusal: `ERROR QUBIT_BUSY` at line 28695, the readout step loop of `zhRecycled`, after 1,739 CPU-s at 5.8 GB footprint ([#28](https://github.com/yezhuoyang/FormalRV/issues/28)).
  - `main`'s VM (`9f5f11ea`) gets further but passed 9 GB after 1,810 s.
  - A small point that reaches the same readout depth (`nA = 34`, `numMults = 18`) validates identically on both VMs.
  - So the stored row is not refreshed. The full-size bisection needs a solo run of about 12 GB.
- **Closure recipe at the paper point:** the stored recipe plus the closure options of the ledger's small-point recipe for Zhou2025 (`SYSC_C4=report`). Compiler contracts only: each VM run passes 9 GB (variant A was stopped at 9.0 GB after 1,755 s).

  | Recipe | Machine | Contract | Contract qubits | Λ | Success | Expected time |
  |---|---|---:|---:|---:|---:|---:|
  | stored | `paper.machine` | 4,376.5 d (VM) | 19,959,960 | 4.10 | 0.0164 | 267,020 d |
  | A: closure, `late-requests` | `paper.machine` | 886.0 d | 24,062,487 | 0.98 | 0.371 | 2,388 d |
  | B: closure, `factory-supply` | `paper.machine` + `output_period`/`delivery` 34 ms / 500 µs | 1,850.6 d | 38,615,516 | 1.84 | 0.157 | 11,812 d |
  | C: A + `premise=one_round_prep` | `Closure_premise/paper_premise.machine` | 772.2 d, conditional on the premise | 24,032,353,871 (a loose contract bound) | 0.88 | 0.411 | 1,880 d |

  - The paper's figure is 5.573 d. Λ and success are `export_hierarchy --expected-attempts` with each contract as the System runtime, at the stored `.qec`'s register.
  - The premise's share of A is 113.8 d a run (12.8%).
  - Round 1's compile figure, 285.5 d, used a smaller recipe. The difference has not been attributed (no ablation).
  - `root-inline` inlines nothing at the paper point (`zhRecycled`'s body names the frame's ancillas and records), so the 8 ms storage cadence (rule 3b) has no program-frame loop to refine. That variant's `.qec` is byte-identical to A's.
- **Shared fixes (announced in #27):** `shape-copies` refused at every paper point with rotation synthesis.
  - It no longer makes a copy whose body would leave the native integers (2^n at n = 2048).
  - A copy's overflowing `requires` clause is dropped (`Qec_requires.attach`).
  - Gadgets the program never calls, such as `synthItem*`, are no longer deleted.
  - Test: `compiler/test/rank_copies.ml`.
- **F08:** moved to the authors' gap. At the paper point, `case-rotations`' truncation needs m = 26 (2^26 arms a bit) to fit the 10⁻⁴ synthesis budget.
- **F12:** unchanged.

## Lane big

Paper-level results of GidneyEkera2021, CainXu2026, Beverland2022 and Pinnacle go here.
