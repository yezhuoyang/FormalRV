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

### VM of record `3e1d8ee4` (6 November 2026)

- **Stored points rerun** at `closure/verify-mac` d317c1c68, one at a time. Each has its stored status, runtime and peak:

  | Point | Stored (VM) | Rerun on `3e1d8ee4` |
  |---|---|---|
  | Gidney2025 `Strict_q1054k_shares` (the System row) | 586,232,220,930,274 ns, 1,053,667 qubits (`070b95d3`) | the same, 1,868 CPU-s, 5.7 GB |
  | Gidney2025 `Counterfactual_q1054k_guard_windows` (`--memory-tails`) | 574,585,943,241,604 ns, 1,053,667 (`070b95d3`) | the same, 219 CPU-s, 5.7 GB |
  | Gidney2025 `Counterfactual_q2M`, at 1.5 M and 2 M qubits | 4,939,112,097,804,232 ns, 1,116,399 (`070b95d3`) | the same, 119 and 117 CPU-s, 6.8 GB |
  | Jacinto2026 PaperPoint | 3,214,528,353,010,346 ns, 22,786,922 (`070b95d3`) | the same, 809 CPU-s, 12 GB |
  | Jacinto2026 `decoders_12361_bandwidth_1224` | 3,778,199,541,184,573 ns, 22,786,922 | the same, 795 CPU-s, 12 GB |
  | Jacinto2026 `floor_route_1000_factories_1` | 6,279,671,302,599,985 ns, 20,524,970 | the same, 859 CPU-s, 12 GB |
  | Jacinto2026 `route_latency_1000` | 5,541,222,159,847,226 ns, 22,786,922 | the same, 1,053 CPU-s, 12 GB |
  | Jacinto2026 `ge21_rule` | 3,852,012,388,204,093 ns, 20,892,170 | the same, 950 CPU-s, 13 GB |

  - Gidney2025's points ran by their folders' recipes; the `_070b95d3` verdicts are renamed `_3e1d8ee4` and replaced, and the hierarchy's System row names `3e1d8ee4`. Jacinto2026's ran as `point_folder` reruns a point, and `point_folder verify` passes on all five.
  - The new field `source_record_reads` is "not shown written" on all of them, none refused: at most 1.02–1.06·10⁹ bits (Gidney2025) and 2,625,059,092 bits (Jacinto2026) of source records whose write the VM cannot show to come first. The Jacinto2026 listings predate the source-record stores of f0391c323.
- **Not rerun:**
  - Gidney2025Fixed `PointOfRecord` (32.71 d, `0919f047`), for memory: killed at a 20 GB cap after 1,650 s.
  - Zhou2025 PaperPoint (4,376.5 d, `0919f047`), for memory: it needs 25–30 GB.
  - Gidney2025Fixed `Steps/1_s8_d27` (`0919f047`) and Jacinto2026 `Counterfactual_ready_magic` (`e2d72522`): they hold no listing.
- **Gidney2025's closure listings** (phase 3 below: compiler 47e6eb929 + r12, `ancilla-headroom=4000`, listings in lane mac's scratch), rerun on 6–7 November 2026, strict, `--require-specs`, one at a time. Each has its stored status, runtime and peak (1,519–1,583 CPU-s, 4.2–5.6 GB each):

  | Figure (listing md5) | Machine | Runtime | Peak qubits |
  |---|---|---:|---:|
  | C (`fe06100f`) | the premise machine, 1,054,000 qubits | 510,299,656,074,194 ns = 5.906 d | 1,053,667 |
  | C (`051e075a`) | raised, 1.2 M qubits and 1,800 decoders | 487,662,731,234,294 ns = 5.644 d | 1,100,791 |
  | the surgery premise alone (`fad10f7f`) | raised | 370,473,302,060,422 ns = 4.288 d | 1,124,353 |
  | the call premises alone (`9a25f947`) | raised | 275,885,782,056,942 ns = 3.193 d | 1,184,698 |
  | A (`48edbfef`) | raised | 230,201,992,095,578 ns = 2.664 d | 1,184,698 |

  - The three premise figures are `conditional_on_premises`. `source_record_reads` is "not shown written" on all five, at most 1,021,380,997 bits.
  - Not rerun: phase 2's refusals, and round 7's listing on the stored machine (md5 `25c4c94a`, the same 5.906 d on `070b95d3`).
- **Jacinto2026's closure,** strict, 22,790,265 qubits each:

  | Run | Runtime |
  |---|---:|
  | C without `software-frames` | 1,728,288,411,095,918 ns (20.00 d) |
  | C with `software-frames` (compiler b00d4a233) | 1,687,156,980,535,958 ns (19.53 d) |
  | A without `software-frames` | 1,546,430,093,697,158 ns (17.90 d) |
  | A with `software-frames` (compiler b00d4a233) | 1,487,740,570,202,674 ns (17.22 d) |

  - With the source-record stores of f0391c323 but before #34's fixes, the listing with `software-frames` was refused by 2 ns (`RECORD_NOT_READY`). The old 19.53 d (1,687,156,947,330,794 ns, 3 November, compiled before f0391c323) rested on unchecked guards.
  - All four come from lane mac's gate on the candidate v11 `c5b941ba` (listings in scratch, md5 `0da2f9c7`, `c0e46b15`, `378ef80e`, `b652dceb`); `3e1d8ee4` is v11 with the twelfth review's two fixes. The two with `software-frames` were rerun on `3e1d8ee4` with the same figures (1,301 and 1,236 CPU-s, 14 GB; A `conditional_on_premises`). Their `source_record_reads` is "not shown written", at most 3,779 bits.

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
  - **On the fixed VM `070b95d3` (3 November 2026, the solo slot, verify-mac 6b10e7645):**
    - The stored listing, strict, ran with no refusal until it hit the 18 GB footprint cap: 18,432 MB after 2,755 s, about 2,750 CPU-s. There is no verdict, so the stored row is not refreshed.
    - The VM of record refused at 1,604–1,739 CPU-s and 5.8 GB, so with the fix the walk goes on past that point and then outgrows 18 GB. The stored verdict took 4,030 CPU-s.
    - The closure (C) and premise (A) paper-point runs were not started; the solo slot's instruction was to stop if the stored point did not fit. All three need a machine with more than 18 GB.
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
  - **Paper point: not rerun on `070b95d3`, for memory.** The stored rerun outgrew 18 GB on this computer (above). Lane big's computer has 32 GB shared, about 17 GB free, and declined the run on #27 (3 November 2026). The stored row keeps its `0919f047` verdict, which is superseded. C and A at the paper point have no VM verdict. Zhou2025's attribution rests on the small point above and on the paper-point contracts in the table above (C, the premise's share 12.8%).

### Gidney2025 and Gidney2025Fixed (2 November 2026)

- **R1 against the chain lowerer at the small point (3 November 2026, compiler 47e6eb929, VM `070b95d3`).** With the options off they differ in two patterns, and both differences are ours.
  - **The CX with its `Z_c` quarter first** (as the Toffoli fusion leaves it). R1 fuses it under `fuse-cx-pair` (`Rules1.match_fused`, second case), and `Lower_fuse.match_fused` has no such case.
    - On the final check's baseline recipe, the chain gives 90,455,357 ns and R1 81,758,722 ns, the same 189,306 qubits, both `RESOURCE_VALIDATED`.
    - On the closure recipe, porting the case changes `gidneyFirst` only (24 `|Y+>` preparations against 27) and leaves the verdict at 37,693,044 ns and 369,032 qubits: the CNOT is off the critical path.
    - The port was not installed. It does not move C. Under `fuse-cx-pair` it would change stored-recipe listings on both lanes when they are regenerated.
  - **The reset read whose guard holds only the correction** (`mxDescending`). R1 reads it, while the chain reads it only under `read-frames` or `reset-read-transported`, so the closure recipe already has it.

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
- **Gap attribution, phase 2 (3 November 2026)** (details: [`Closure_premise/README.md`](../../FormalRV/Audit/Gidney2025/Resource/Inputs/Closure_premise/README.md#phase-2-the-paper-point-3-november-2026)):
  - **Stored verdicts on `070b95d3`.** All are `RESOURCE_VALIDATED` with their stored figures, and each is installed by its folder's recipe:
    - the System row `Strict_q1054k_shares`, 586,232,220,930,274 ns (2,130 CPU-s, 5.6 GB);
    - `Counterfactual_q1054k_guard_windows` (`--memory-tails`), 574,585,943,241,604 ns;
    - `Counterfactual_q2M` at 1.5 M and 2 M qubits, 4,939,112,097,804,232 ns.
    - The hierarchy's System row now names `070b95d3`.
  - **C:** `RESOURCE_VALIDATED` (strict), **5.906 d**, 1,053,667 qubits on `070b95d3`. The compiler 47e6eb929 + r12 regenerates the listing byte for byte (md5 `25c4c94a`).
  - **A (compiler 47e6eb929 + the shared fixes r12):** **refused**, `CAPACITY_NOT_ADMITTED`, 1,184,698 qubits against 1,054,000. Its contract is 2.871 d.
    - The call premises alone are refused at the same peak.
    - The peak is in `gLoop1` (522,010 against C's 398,782): the paper's 170,352-qubit compute region, as the addition premise's workspace, sits beside our own live qubits there.
    - The workspace is not shrunk, so no attribution is computed.
    - The surgery premise alone is 177 qubits over (1,054,177).
    - All three needed `ancilla-headroom=4000`: without it, C6 refuses at an ancilla bandwidth of 167,116 against 166,776.
  - The recipe has no `patch-loads`, so #36 does not apply. The figures predate lane big's fix.
- **Gap attribution, phase 3 (3 November 2026):**
  - **Why A does not fit:** loop 1's lookup is inline in the source (`Gidney2025.prog`, `gLoop1`). Its uncomputation follows the addition, so no recipe makes it a `lookupPP` call, and the `lookup` premise cannot cover the paper's largest lookup.
  - **The raised machine (ours, declared in `Closure_premise/`):** 1.2 M qubits and 1,800 decoders. At 1.2 M qubits with 1,550 decoders the VM refuses A on decoders: a reservation of 1,738. That is the compiler's root bound too (880 for the program, 858 for the background maintenance), printed `ABOVE` and not refused because it is not exact.
  - **Figures on it,** strict on `070b95d3` (rerun on `3e1d8ee4` with the same figures, above), `ancilla-headroom=4000`, compiler 47e6eb929 + r12:
    - C, 5.644 d;
    - A, **2.664 d** (`conditional_on_premises`);
    - the surgery premise alone, 4.288 d;
    - the call premises alone, 3.193 d.
  - **Attribution** (`premise_attribution`): A closes 58.0% of C − P (2.980 d). The surgery step alone closes 26.4%, the operation costs alone 47.7%.
  - **The residual A − P = 2.161 d:** the inline lookup and phaseups, our extra additions, and cold streaming.
  - **The raise's effect on C:** 0.262 d. C on the stored machine with the same headroom is 5.906 d, the round-7 C exactly.
  - **Expected time** (nine samples): C 142.8 d (131.1 d raised), A 39.2 d, the paper's 4.96 d.
  - **A on the stored machine stays refused:** 1,184,698 qubits against 1,054,000.
- **Shared code:**
  - `Shape_copies`' guard (70c21c20c) also stops at a conditional (`IfLt`). Its log now says why a copy is not made. Test: `compiler/test/rank_copies.ml`.
  - Issues: #30 (`record-fanout`, open), #31 (closed by 70c21c20c), #33 (`factory-supply`, open).

### Jacinto2026 (3 November 2026)

- **Stored verdicts on the VM of record (`070b95d3`, the #28 fix):** every point that holds a listing is `RESOURCE_VALIDATED` with its stored runtime and peak. Each was installed by the folder's recipe: `point_folder install-paper --replace` for the paper point, and `point_folder install` for the sensitivity points, after moving the old folder aside. `point_folder verify` reports no errors on all five.

  | Point | Stored (VM) | Rerun on `070b95d3` |
  |---|---|---|
  | PaperPoint | 3,214,528,353,010,346 ns (37.21 d), 22,786,922 qubits (`0919f047`) | the same, 792 CPU-s, 12 GB |
  | `decoders_12361_bandwidth_1224` | 3,778,199,541,184,573 ns, 22,786,922 (`36c8cf47`) | the same, 810 CPU-s, 12 GB |
  | `floor_route_1000_factories_1` | 6,279,671,302,599,985 ns, 20,524,970 (`36c8cf47`) | the same, 692 CPU-s, 12 GB |
  | `route_latency_1000` | 5,541,222,159,847,226 ns, 22,786,922 (`36c8cf47`) | the same, 798 CPU-s, 13 GB |
  | `ge21_rule` | 3,852,012,388,204,093 ns, 20,892,170 (`36c8cf47`) | the same, 803 CPU-s, 12 GB |
  | `Counterfactual_ready_magic` | holds no listing; its recompile needs 11.6 GB | not rerun |

  - **On the VM before the fix (`4323ff7e`):** all five were refused with `QUBIT_BUSY` at line 62043. That line is the semiclassical readout loop right after `call jcMultiplication`, in `jcRecycled`'s `for m` step loop: #28's shape.
  - **The #28 probe:** a scratch copy of `4323ff7e` with a use's window at `time` validated the paper point with the stored figures, 789 CPU-s, 13.3 GB ([#28](https://github.com/yezhuoyang/FormalRV/issues/28#issuecomment-6600160656)).
- **Closure recipe at the paper point:** **`RESOURCE_VALIDATED`**, strict, at **1,687,156,947,330,794 ns = 19.527 d**, 22,790,265 peak qubits (contract 25,446,694). That is 47.5% below the stored row.
  - The VM run: VM `070b95d3`, 1,074 CPU-s, 14.3 GB footprint, with `FORMALRV_VM_STRUCTURE_LIMIT=4000000000`. With the default limit it stops at 26 s with `STRUCTURE_LIMIT` (2,000,000 summary nodes at line 77844). The limit bounds the walk's size, not a rule.
  - The compiler: lane big's #34 fix, `closure/missing-features` 3aef26d3f, on `closure/verify-mac` 0dc3004b8. The listing's md5 is `b57994f0`. Its compile took 1,445 s and 8.6 GB.
  - **Before #34's fix:** the first run, at 6673b255a (listing `f48e29db`), validated at 1,687,143,379,409,388 ns, 1,060 CPU-s. Every line that differs between the two listings is a time. Frame-table updates that followed a guard's last read now start 1 ns later, and what comes after them moves. That adds 13.6 s over the run (+0.0008%).
  - **The recipe:** the stored one plus QEC `reset-read-linear`, `toggle-fold`, `record-fanout` and System `seam-layer`, `merge-prep`, `stream-decodes`, `cell-decode`, `prompt-releases`, `heavy-route`, `late-prep`, `wide-loops`, `guard-windows`, `software-frames`, `reset-once`.
  - **How it was found:** greedily, largest single gain first, keeping an option only if the compile passed and was faster. Every one of the eight gainers was kept: 2,791.1 → 2,428.6 → 2,121.0 → 1,947.8 → 1,834.8 → 1,790.9 → 1,743.9 → 1,687.1 (·10¹² ns).
  - **The full small-point recipe:** stopped at the 16 GB cap after 2,170 s. With `SYSC_CLEAN_MEMO=1` and `FORMALRV_HEAP_BUDGET_MB=10000`, each greedy compile peaked at 7.6–9.6 GB.
  - **Each option alone,** on the stored recipe (contract, compile only; the stored row is 3,214,528,353,010,346 ns):

    | Option | Contract | Change |
    |---|---:|---:|
    | System `seam-layer` | 2,791,069,953,017,598 | −13.2% |
    | QEC `reset-read-linear` | 2,804,276,614,868,906 | −12.8% |
    | System `merge-prep` | 2,906,896,187,583,306 | −9.6% |
    | QEC `toggle-fold` | 2,974,775,518,085,546 | −7.5% |
    | System `stream-decodes`, `cell-decode`, `prompt-releases`, `heavy-route`, `late-prep`, `wide-loops`, `guard-windows` | 3,101,574,345,298,346 | −3.5% |
    | System `software-frames` | 3,113,756,064,186,756 | −3.1% |
    | QEC `record-fanout` | 3,133,741,173,268,394 | −2.5% |
    | System `reset-once` | 3,157,655,593,955,346 | −1.8% |
    | QEC `parallel-copies` | 3,172,158,506,190,890 | −1.3%, but contract qubits 37,571,568 against the machine's 32,040,090; not kept |
    | QEC `defer-frames` | 3,214,590,168,428,226 | +0.002% |
    | QEC `merge-grids`, `pending-release`; System `call-windows` | unchanged | 0 |
    | System `seam-rounds` | 39,905,582,621,246,944 | ×12.4 |
    | QEC `clone-fan-widths` | refused at C6 (`jcRecycled`'s span) | |

- **Checks of the figure:**
  - **Machine:** `monolithic.machine`, md5 `1c0ba694`, the stored point's own; the same execution inputs (`f37fd3d3`) and background maintenance. No machine value differs, so only compiler options changed.
  - **`software-frames`:** the strict VM validates with it, both before and after #34's fix (3aef26d3f).
  - **Why 19.53 d is below the paper's 20.37 d.** The paper's model applies "logical gates … sequentially" (`appendix_shor.tex`:100), at `T_CX = 4 d t_c` (`appendix_lattice_surgery.tex`:24) and `T_CCX = 7d + 1.5 T_CX + t_r` (`appendix_magic_state_v2.tex`:173). Its gate counts (`appendix_shor.tex`:66–98) at n = 2048, c_pad = 28, w = 10, with initializations upstream, give per step:
    - lookup 0.905 s, adder 2.562 s (1.598 s of it its 11,410 sequential CNOTs), unlookup about 0.07 s;
    - about 3.5 s in all (20.37 d over 504,192 steps is 3.49 s).

    Ours, VM-validated, per step (`jcLookupAdd`):
    - lookup 1.218 s, adder 1.921 s, unlookup 0.199 s;
    - 3.338 s in all.

    So the whole saving is in the adder, where our schedule runs the CNOTs on disjoint patches together. On fix-ups we are more conservative than the paper: we reserve all three CZs, where it prices 1.5. The parallel CNOTs rest on our machine: any-to-any links with non-binding routing, a value of ours since the paper states none. The paper's compact layout moves "one routing patch at a time" (F22), and the guide prices that difference as a credit of 501.1 ms for patch moves plus 429.5 ms for interaction access per step. With those, our step would be about 4.27 s, above the paper's. **The per-run figure below the paper is therefore our routing model's credit (F22), not a gap the paper owes**, and should not be quoted as beating it.
  - **Expected time** (`export_hierarchy --expected-attempts --system-runtime`, the closure runtime as the System row):

    | Row | Λ | Success | Attempts | Expected time |
    |---|---:|---:|---:|---:|
    | paper | — | 0.983 | 1.017 | 20.72 d |
    | stored | 0.566 | 0.4937 | 2.025 | 75.35 d |
    | closure | 0.301 | 0.6439 | 1.553 | **30.33 d** (×1.46 the paper's) |

    The expected-time gap is the success bound: our proved source success and the idle Λ over the run, against the paper's 0.983, including F31's linear count, which does not follow (`PaperPointCompl.linear_count_not_implied_at_point`).
- **Gap attribution:** the inventory is [`Closure_premise/README.md`](../../FormalRV/Audit/Jacinto2026/Resource/Inputs/Closure_premise/README.md).
  - **(a):** factory 4, `t_c` = 1 µs and `t_r` = 10 µs, already in `monolithic.machine`.
  - **(b):** none.
  - **(c):** the fix-ups at their expectation, 1.5 CNOTs per Toffoli (F09): `expected_fixup` at 210 µs, lowered by `--opt premise=expected_fixup` (048b629fa) on [`Closure_premise/monolithic_premise.machine`](../../FormalRV/Audit/Jacinto2026/Resource/Inputs/Closure_premise/monolithic_premise.machine). The machine also declares `expected_fixup2` at 140 µs (1 `T_CX`, **ours**) for a group of two corrections. None occurs at this point, since each lookup node's AND in `jcQROM` is a CCZ injection with three corrections, so it is used 0 times.
  - **(d):** the compact layout with moves (F22, a credit), the decoder counts, the F31 coset deviation (a success-model claim), and the seam and distributed items.
  - **The A run:** C's recipe plus System `premise=expected_fixup`, compiled with 3aef26d3f (verify-mac 0dc3004b8) from C's QEC listing, which this compiler prepares byte for byte.
    - Compile: 14 constructions lowered, 1,200 s, 8.6 GB.
    - Strict VM `070b95d3` (the structure limit as for C): **`RESOURCE_VALIDATED`, `conditional_on_premises`, 1,487,740,536,997,510 ns = 17.219 d**, 22,790,265 peak qubits, 1,078 CPU-s, 14.3 GB. The listing's md5 is `a6088939`.
    - Before #34's fix, at 6b10e7645 (listing `1667396a`), it validated at 1,487,738,672,010,228 ns. The change is of C's kind and adds 1.9 s.
    - `expected_fixup` runs 1,604,348,336 times, the VM's count of CCZ injections.
  - **The split per run:** P 20.37 d, S 37.21 d, C 19.53 d, A 17.22 d.
    - S − C = 17.68 d was removed by our closure features.
    - C − A = 2.31 d (11.8% of C) is the premise's share: the paper's claim that a reactive controller applies only the corrections that fire, where C reserves all three CZs. It is the authors' to demonstrate.
    - A − P = −3.15 d. Per step A takes 2.942 s (lookup 1.099, adder 1.680, unlookup 0.162 s) against the paper's about 3.49 s (0.905, 2.562, about 0.07 s). The adder's 0.88 s is the parallel CNOTs on our any-to-any routing, F22's credit, which the guide prices at 0.93 s a step (about 5.4 d). Our lookup and unlookup are 0.19 s and 0.09 s slower. With F22's credit, A would be about 22.6 d, about 2.3 d above the paper; that remainder is ours.
  - **In expected time:** A is 25.83 d (Λ 0.266, success 0.6666, 1.500 attempts).
    - C − A = 4.50 d.
    - A − P = 25.83 − 20.72 = 5.11 d, the success model's (F31 and ours).
  - `premise_attribution.exe --base C --with expected_fixup=A --all A --paper 1759680597366400` prints the per-run rows. Its share column is empty because C and A are both below the paper.
- **Not done:** the `Counterfactual_ready_magic` rerun (no listing).

## Lane big

Paper-level results of GidneyEkera2021, CainXu2026, Beverland2022 and Pinnacle go here.
