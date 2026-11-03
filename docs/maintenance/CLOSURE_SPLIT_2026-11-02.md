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

The VM of record for this verification is sha1 `070b95d3f3b96d9708a0d409b227c0b9cfe762ae` (`symsum.ml` `0ef7819a…`), from 3 November 2026: `4323ff7e` plus the #28 fix (owner's approval and an independent review; `docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`, "A false refusal of the frame's slack, fixed"). Verdicts on `4323ff7e` are superseded and are rerun on it.

## Stored verdicts

Each lane reruns the stored machine points of its own papers on the VM of record, with `ftq_vm/ocaml/points` `point_folder verify --rerun`. The 73 GidneyEkera2021 Sensitivity points hold no listing; on `main` too, `scripts/check_audit_layout.py` fails on exactly these. They belong to lane big.

## Ledger

- **Rows:** each lane updates only its papers' rows in `FEATURE_CLOSURE_2026-11-01.md`.
- **Totals:** recomputed by whichever lane merges last, after both lanes' rows are in.
- **Conflicts** in the ledger are resolved by keeping both lanes' rows.

## Gap attribution

Owner decision (3 November 2026): after the #28 VM fix is installed, each lane attributes what remains of its papers' gaps, so that the ledger says how much is the authors' and how much is ours ([#27](https://github.com/yezhuoyang/FormalRV/issues/27#issuecomment-6605721869)).

- **Figures:**
  - P: the published figure.
  - S: the stored row.
  - C: the closure recipe at the paper point, VM strict where it fits.
  - A: C plus every premise the paper states, granted at the paper's own claim through the premise layer ([`PREMISE_LAYER.md`](../design/PREMISE_LAYER.md)). A uses `spec premise.NAME` with its `source` line, `--opt premise=NAME` and a `Closure_premise/` machine input. Its verdict is `conditional_on_premises` and is never a figure of record.
- **Inventory:** each claim the paper relies on without demonstrating it gets its line, its stated cost and one of four classes:
  - (a) already a value of the stored machine;
  - (b) an existing premise kind;
  - (c) a new premise kind: an opt-in lowering in shared code, announced in #27 first. The VM's premise rule is generic and needs no edit.
  - (d) no cost stated: it cannot be priced and stays an authors' gap with no number.
- **The split** (`compiler/bin/premise_attribution.exe --base C --with … --all A --paper P`):
  - S − C is what our closure features removed.
  - C − A is the premises' share, the authors' to demonstrate. It is given for each premise alone and for all together, since the savings need not add.
  - A − P is the residual: a class-(d) construction or still ours. It is inspected and named, not assumed.
- **Rules:** only premises the paper states, at the paper's own claim, and no stand-in for an unspecified construction.
- **Where results go:** each lane's section below, and the ledger's table "Gap attribution".

## Lane mac

Paper-level results of Gidney2025, Jacinto2026 and Zhou2025 go here.

### Zhou2025 (2 November 2026)

- **Stored verdict:** the VM of record (`4323ff7e`) refuses the stored paper point. Its stored verdict, from VM `0919f047`, is `RESOURCE_VALIDATED` at 378,129,354,174,176,400 ns.
  - The refusal: `ERROR QUBIT_BUSY` at line 28695, the readout step loop of `zhRecycled`, after 1,739 CPU-s at 5.8 GB footprint ([#28](https://github.com/yezhuoyang/FormalRV/issues/28)).
  - It is a false refusal, introduced between `main`'s VM (`9f5f11ea`) and round-3 (`d83cdcea`) ([#28, bisection](https://github.com/yezhuoyang/FormalRV/issues/28#issuecomment-6596355132)).
    - In trip m = 4 the readout loop starts when the multiplication (line 28694) ends. The multiplication's last use of the exponent patches ends 188.4 s before that.
    - The VM of record lays the loop's windows on those patches from 222.1 s *before* the loop's start, so they meet the multiplication's hold.
    - The cause is round-3's widening of a use's window by its frame's base slack (`uses` start at `time - a.aslack`). After an inner loop whose span varies over the region, the slack is computed from a lower bound of the base far below its least value.
    - A 15-line listing reproduces it. `main` validates it at 3,520 ns, round-3 and record refuse it, and a scratch copy of the record VM without the widening validates it at 3,520 ns.
    - `main`'s VM lays the same loop's windows from the loop's start (traced on the stored listing past the trips the record VM refuses). It cannot finish the stored listing in 13 GB: it was stopped at 13.3 GB after 2,405 s.
  - It is probably Beverland2022's refusal too ([#29](https://github.com/yezhuoyang/FormalRV/issues/29)). The VM change is the owner's decision (#27), so the stored row stays unrefreshed: "#28, pending the owner's VM decision".
- **Closure recipe at the paper point:** the stored recipe plus the closure options of the ledger's small-point recipe for Zhou2025 (`SYSC_C4=report`). These are compiler contracts only; no variant has a VM verdict.
  - A, built before `rank-copies` at paper points (f06c6cc06): stopped at 9.0 GB after 1,755 s.
  - A2, the same recipe rebuilt after it: on the VM of record, stopped at the 13 GB cap (13.3 GB after 5,620 s), with no refusal before then.
  - B and C were not run on the VM, since A does not fit.

  | Recipe | Compiler | Machine | Contract | Contract qubits | Λ | Success | Expected time |
  |---|---|---|---:|---:|---:|---:|---:|
  | stored | stored | `paper.machine` | 4,376.5 d (VM `0919f047`) | 19,959,960 | 4.10 | 0.0164 | 267,020 d |
  | A: closure, `late-requests` | `069ee71ba` | `paper.machine` | 886.0 d | 24,062,487 | 0.98 | 0.371 | 2,388 d |
  | A2: A, rebuilt | `a4a827721` (with `rank-copies` at paper points) | `paper.machine` | 880.2 d | 24,062,487 | 0.97 | 0.373 | 2,360 d |
  | B: closure, `factory-supply` | `069ee71ba` | `paper.machine` + `output_period`/`delivery` 34 ms / 500 µs | 1,850.6 d | 38,615,516 | 1.84 | 0.157 | 11,812 d |
  | C: A + `premise=one_round_prep` | `069ee71ba` | `Closure_premise/paper_premise.machine` | 772.2 d, conditional on the premise | 24,032,353,871 (a loose contract bound) | 0.88 | 0.411 | 1,880 d |

  - The paper's figure is 5.573 d. Λ and success are `export_hierarchy --expected-attempts` with each contract as the System runtime, at the stored `.qec`'s register.
  - B and C were built before `rank-copies` at paper points and were not rebuilt.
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
- **Gap attribution, phase 1 (3 November 2026):** the inventory of the paper's premises is in [`Closure_premise/README.md`](../../FormalRV/Audit/Zhou2025/Resource/Inputs/Closure_premise/README.md#inventory-of-the-papers-premises). It lists 14 claims:

  | Class | Count | Claims |
  |---|---:|---|
  | (a) | 9 | already in the stored machine or lowering (the factory row counts in (a) for its footprint and in (d) for its latency) |
  | (b) | 1 | `one_round_prep` |
  | (c) | 1 | `pipelined_round`, the SE measurement under the next move (`main.tex`:640, 706–708) |
  | (d) | 4 | one rotation per bit (F08), the exponent length (Z1), the factory latency, decoding at scale |

  - `pipelined_round` is lowered since 048b629fa. Lane mac's r11 change (announced on #27) extends it to every block's round after a transversal gate, the target's too.
  - **Small point** (`gLaRunwayAt`, bits = 8, d = 27; compiler 048b629fa + r11, VM `070b95d3`, `RESOURCE_VALIDATED --require-specs`):

    | Figure | Runtime | Change from C |
    |---|---:|---:|
    | C | 2,424.4 ms | |
    | A, `one_round_prep` | 1,434.9 ms | −989.5 ms |
    | A, `pipelined_round` | 2,408.6 ms | −15.9 ms; 417 executions; peak qubits +53,205 |
    | A, both | 1,419.1 ms | −1,005.4 ms (41.5%) |

    `pipelined_round` saves little because each transversal step waits for its 1 ms decode after the readout. Details are in [`Closure_premise/README.md`](../../FormalRV/Audit/Zhou2025/Resource/Inputs/Closure_premise/README.md#small-point-3-november-2026).
  - The paper-point runs (the stored rerun on `070b95d3`, then C and A) wait for the solo slot.

### Gidney2025 and Gidney2025Fixed (2 November 2026)

- **Stored verdicts on the VM of record (`4323ff7e`):**

  | Point | Stored | Rerun |
  |---|---|---|
  | Gidney2025 `Strict_q1054k_shares` (the System row) | `RESOURCE_VALIDATED`, 586,232,220,930,274 ns (6.785 d), 1,053,667 qubits, VM `d83cdcea` | the same verdict, 2,175 CPU-s, 5.9 GB; installed by the folder's recipe |
  | Gidney2025Fixed `PointOfRecord` | `RESOURCE_VALIDATED`, 2,826,285,906,761,919 ns (32.71 d), 2,287,136 qubits, VM `0919f047` | not rerun: stopped at 9.5 GB after 430 s, and at 9.35 GB after 680 s with `OCAMLRUNPARAM=o=40`; it needs the bigger computer |
  | Gidney2025Fixed `Steps/1_s8_d27` | holds a verdict but no listing | cannot be rerun |
  | Gidney2025 `Counterfactual_q1054k_guard_windows`, `Counterfactual_q2M` (superseded) | VM `b2e1ff91` (`--memory-tails`), `9dabe3ba` | the same verdicts: 574,585,943,241,604 ns, 1,053,667 qubits (`--memory-tails`); 4,939,112,097,804,232 ns, 1,116,399 qubits at 1.5 M and at 2 M qubits; 145–226 CPU-s, at most 5.8 GB. Each was installed beside the old one by its folder's recipe |

  - The System row's cold `.qec` changed by one line: `lookupPP`'s carried `requires` (the pairing fix below). The listing is byte-identical (md5 `bd062f26`), so the hierarchy's QEC row was regenerated: 159,627,796,987,000 ns, the same as before.
- **Closure recipe at the paper point (20,980 primes):** `RESOURCE_VALIDATED` (strict) at **510,299,656,074,194 ns = 5.906 d = 141.7 h**, 1,053,667 qubits, on the stored machine (`local_q1054k.machine`).
  - That is 13.0% below the stored row (6.785 d) and 11.7 times the paper's 12.07 h.
  - VM `4323ff7e`, 2,316 CPU-s, 5.7 GB. Compiler: `closure/verify-mac` a4a827721 with this round's patch. Listing md5 `25c4c94a`, in scratch.
  - Expected time (`export_hierarchy --expected-attempts --system-runtime`): Λ = 0.910, success 0.3723 per useful sample, 2.686 attempts, so 15.9 d per useful sample and **142.8 d for nine**, against the stored row's 188 d.
  - The recipe: the stored strict recipe plus QEC `clone-fan-widths`, `defer-frames`, `toggle-fold`, `parallel-copies` and System `merge-prep`. It was found greedily: largest single gain first, and an option was kept only if the compile passed and was faster.
  - The ledger's full small-point recipe does not compile at the paper point. `record-fanout` refuses the lowering (#30); `factory-supply` overruns the parallel gates (#33). With the rest, the compile is refused: `no schedule keeps the live-qubit budget 47457` with all QEC options and no `frame-order`; C4 with `frame-order`; C6 with the stored `.qec` and all the new System options.
  - Each option alone, on the full stored recipe (contract runtime, compile only; the stored row is 586,232,220,930,274 ns):

    | Option | Contract | Change |
    |---|---:|---:|
    | QEC `clone-fan-widths` | 560,272,756,985,714 | −4.4% |
    | QEC `merge-grids` | 575,146,151,436,674 | −1.9%, but C6 refuses it with `clone-fan-widths` (`gPrimes`) |
    | QEC `defer-frames` | 575,088,026,308,588 | −1.9% |
    | QEC `toggle-fold` | 578,705,110,295,874 | −1.3% |
    | QEC `parallel-copies` | 583,543,389,056,026 | −0.5% |
    | QEC `merge-batches`, `prefetch-requests` | unchanged | 0 |
    | QEC `pending-release` | 615,348,680,124,474 | +5.0% |
    | QEC `prefetch-magic` | 858,830,828,983,904 | +46.5% |
    | QEC `shape-copies`, `carry-fold` | refused at C4 (`frame-order`) | |
    | QEC `record-fanout` | lowering refused (#30) | |
    | System `merge-prep` | 557,321,817,237,920 | −4.9% |
    | System `case-windows`, `frame-layers` | 586,231,104,878,194 | −1.1 s |
    | System `call-windows`, `transversal-layers`, `reset-once`, `clone-requires`, `div-blocks`, `magic-in-apart`, `patch-loads`, `replan-once`, `point-ends`/`point-checks`, `split-hulls`, `literal-members`, `site-blocks` | unchanged | 0 |
    | System `seam-layer` | 603,189,394,525,979 | +2.9% |
    | System `software-frames` | 619,909,996,506,980 | +5.7% |
    | System `exact-clocks` | 753,934,272,937,814 | +28.6% |
    | System `closed-spans` | 765,812,092,172,264 | +30.6% |
    | System `seam-rounds` | refused at C6 (`gLoop1`) | |

  - `frame-order` and `unroll-small`, which the small-point recipe dropped, are worth 20.0% and 5.4% here. Without both, the stored `.qec` compiles to 775,037,187,381,152 ns; without `frame-order` alone, to 733,228,437,085,222 ns.
- **F27 at the paper point** (6 factories, P = L = 150 µs): with supply on both CCZ contracts, maintenance 365,806 + supply 112,320 = 478,126 parallel gates, against the machine's 461,136 (#33).
  - Lane big's construction for GE2021 was applied here (`FormalRV/Audit/Gidney2025/Resource/Inputs/Closure_supply/`). Supply is on `factory_autoccz` only: every Toffoli is an `|AutoCCZ>` request, and its 6 factories are the paper's six (l.1171).
  - With supply on that contract alone, the stored machine overruns its routing: the second reservation is 92,400 + 33,750 qubits/µs, against 121,680. So each service is raised by exactly the 6 factories' load (ours), and qubits are unchanged.
  - The compile gives 602,928,552,547,014 ns (6.978 d). The strict VM refuses: `CAPACITY_NOT_ADMITTED`, 1,153,445 qubits against 1,054,000, since the always-on factories hold 106,758 qubits for the whole run.
  - So F27 has no VM figure at the paper point; more qubits would be the owner's machine assumption.
- **F29 done** (per-subroutine `compact-layout`).
  - Our bug: the carried `requires` paired renamed formals (`qecParamN`) with the source formals by their numbers. That is wrong after two hygiene runs, or when a source formal is gone (`Qec_requires.pair_renamed`).
  - Under `compact-layout`, a carried conjunct that is false at a call the point closes is dropped (`Qec_requires.drop_false_at_calls`).
  - Test: `compiler/test/requires_renames.ml`.
  - Small point `gOnePrime(0)`, without and with `compact-layout`: 37,196,427 → 37,351,615 ns and 369,032 → 321,570 qubits, both `RESOURCE_VALIDATED`.
  - The fix corrects stored `.qec` files built with `--requires`; lane big was told in #27.
- **F14, F17, F30:** still partial (ledger).
  - F14: `defer-fixups` fires on no site, also with frames across gadgets.
  - F17: the release-first half-split grid is not built.
  - F30: at the paper point, `site-blocks` leaves the verdict unchanged, since the yoked round helper keeps its routes.
- **Gap attribution, phase 1 (3 November 2026):** the inventory and a draft premise machine are in [`FormalRV/Audit/Gidney2025/Resource/Inputs/Closure_premise/`](../../FormalRV/Audit/Gidney2025/Resource/Inputs/Closure_premise/README.md). 24 claims:
  - (b): item 4, `bridged_measure` at the paper's 25 µs surgery step, granted to hot merges only (`@Surface`, built in the shared batch r10);
  - (c): items 9–11, the paper's 2 / 2 / 1 ms operation costs, through the `call` kind (built in r10; the gadget mapping is a draft, the phaseup not identified);
  - (d): items 14, 15 and 18–22.
  - At the small point (VM `070b95d3`): audited 37,196,427 ns; `bridged_measure`, 27,878,254 ns (721 executions) once #35 was fixed; the draft call premises, 40,072,811 ns (the paper's 2 ms claims are for wider operations than this point's).
- **Shared code:**
  - `Shape_copies`' guard (70c21c20c) also stops at a conditional (`IfLt`). Its log now says why a copy is not made. Test: `compiler/test/rank_copies.ml`.
  - Issues: #30 (`record-fanout`, open), #31 (closed by 70c21c20c), #33 (`factory-supply`, open).

## Lane big

Paper-level results of GidneyEkera2021, CainXu2026, Beverland2022 and Pinnacle go here.
