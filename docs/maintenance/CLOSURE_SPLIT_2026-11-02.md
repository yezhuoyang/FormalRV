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

Paper-level results of GidneyEkera2021, CainXu2026, Beverland2022 and Pinnacle.
- **Computer:** Windows, 32 GB shared, about 17 GB free for this lane.
- **VM of record:** `0a2ebfcc` (`symsum` `0ef7819a`) since cdab305a4 (8 November 2026), merged into the lane as b59aa3d75; each verdict below on `3e1d8ee4` is rerun on it once. On `0a2ebfcc`, GidneyEkera2021's and CainXu2026's closure rows are `RESOURCE_VALIDATED` at the same figures; Beverland2022's needs more memory than this computer has (lane mac's computer, #27). Before it, `3e1d8ee4` since 7bd9c33d5 (6 November 2026): every stored point and row of the lane that holds a listing is rerun on it, each at its stored figures. Lane mac reran the six stored rows (GidneyEkera2021's PaperPoint, GidneyEkera2021Fixed's PaperPoint and `ge2021_point_d31`, Beverland2022, CainXu2026's pieces, Pinnacle) on `closure/big-reruns-mac`, merged as a9a4d6d23. This lane reran the 73 GidneyEkera2021 Sensitivity points (26755b1d0). After the main merge (6e1efd006), the closure rows were recompiled once and rerun on `3e1d8ee4`: GidneyEkera2021, CainXu2026 and Beverland2022 (its VM on lane mac's computer) are `RESOURCE_VALIDATED`. Pinnacle is not recompiled (owner).

### Shared fixes (announced in #27)

- **f06c6cc06 (#32):** `rank-copies` at paper points. It took time exponential in the rank and did not finish GidneyEkera2021's preparation; it now prepares in 11 s.
- **3aef26d3f (#34):** `software-frames` at paper points.
  - The scheduler had issued a frame-table update at the instant of a guard's last read of the table, which the VM refuses (`RECORD_NOT_READY`). Ledger accesses after a ledger write now start one ns later.
  - A unit that writes the ledger declares its span, and its service window, one ns past its last operation.
  - A case of uneven arms takes their coefficient-wise maximum, not their sum. The ns had doubled CainXu2026's `maskedPhaseParity` (+0.63%).
- **744e75475 (#36):** `patch-loads` with `derive-contracts`. A caller now charges a callee at its printed contract, not at its sweep; GidneyEkera2021's `unaryQROMSegCoh__r7` had printed 2,727 decoders over a call whose contract is 2,767.

### CainXu2026

- **Closure recipe:** the stored recipe (`scripts/regenerate_paper_listings.py`) plus S and `late-requests`, without `transversal-layers`, `div-blocks` and `seam-layer`.
- **Compile:** the stage compiled at the paper point (1,002 s, 10.7 GB, md5 `caafa778`). After the main merge (6e1efd006): 934 s, 10.5 GB, md5 `31d6abc8`.
- **VM:** by pieces, as `reproduce.sh` runs it (`--provenance`).

  | Recipe | VM | 18 pieces | Program end | Against the stored row |
  |---|---|---|---:|---:|
  | stored row | `3e1d8ee4` | `RESOURCE_VALIDATED` | 80,178,156,211,480,799,000 ns (2,540.7 yr) | |
  | **closure, after the main merge** | `0a2ebfcc` | all `RESOURCE_VALIDATED` | **78,758,064,367,853,477,457 ns (2,495.7 yr)**, 400,371 qubits | ×0.982 |
  | closure, after the main merge | `3e1d8ee4` | all `RESOURCE_VALIDATED` | 78,758,064,367,853,477,457 ns (2,495.7 yr), 400,371 qubits | ×0.982 |
  | closure, before the main merge | `070b95d3` | all `RESOURCE_VALIDATED` | 78,758,064,367,700,976,954 ns (2,495.7 yr) | ×0.982 |
  | closure without `software-frames`, `call-windows` | `4323ff7e` | all `RESOURCE_VALIDATED` | 78,758,065,054,327,751,000 ns (2,495.7 yr) | ×0.982 |

  - The paper's figure is 88.5 d, so the closure is still ×10,300.
  - `software-frames` and `call-windows` are admitted since #34, and they save nothing here.
  - The −1.8% is about the same in every piece.
  - The main merge adds 0.15 s over the 2,495.7 yr. The pieces took 15,979 CPU-s on `3e1d8ee4`, at most 4.3 GB a piece.
  - On `0a2ebfcc` every piece has the status, runtime, qubits and contracts it had on `3e1d8ee4`. Only the VM's work counters moved: `summary_nodes_visited` on 9 pieces (at most 119,137,599 → 9,637,925, piece 6.4), the cache hits and cached instances on 5. The pieces took 12,951 CPU-s, at most 5.6 GB a piece.
- **Features:**
  - **F07** (semiclassical readout) is 0.02% of the System runtime.
  - **F08** (exponent recycling) changes qubits only.
  - **F10** (`record-frames`) finds no fix-up to conjugate: no gadget of the stored program measures after its fix-ups.
- **Stored verdict:** the stored row's 18 pieces on `3e1d8ee4`, as `reproduce.sh` runs them: every piece is `RESOURCE_VALIDATED` at its receipt's figures, 2,540.7 yr, in 7,608 CPU-s (820fd4630). Each piece's `source_record_reads` is "not checked", since a piece walks part of the program.
  - The 18 again on `0a2ebfcc` (9 November), here, on the installed listing joined by `read_program` (`c1ed2927`): every piece `RESOURCE_VALIDATED` at its receipt's figures, each verdict equal to the receipt but for `cpu_seconds`, `source`, provenance and the VM's work counters (`summary_nodes_visited` on 9 pieces, cache hits and cached instances on 5). 8,193 CPU-s, at most 7.8 GB a piece. The receipts, `summary.json` and the README's VM rows are replaced.

### GidneyEkera2021

- **Closure recipe:**
  - QEC: the stored passes plus `toggle-fold`, `rank-copies`, `shape-copies`, `clone-fan-widths`, `parallel-copies`, `prefetch-requests`, `record-fanout`, `merge-batches`.
  - System: the stored 25 options plus S, `seam-rounds`, `stream-decodes`, `cell-decode`, `literal-members`.
- **Without `factory-supply`, on the title machine** (compiler 744e75475, 4,160 s, 14.5 GB):
  - Contract: 875,861,276,416,733 ns (243.3 h), 18,020,326 qubits. The stored row is 341.6 h and the paper's figure 5.05 h.
  - VM `070b95d3`, strict: every gadget contract and record check is admitted. The run is refused only at the root: `CAPACITY_NOT_ADMITTED decoders 12,285 > 12,276`.
  - The 9 extra decoders are ours. Each level of the recursion `unaryQROMSegCoh` holds its 9-block patch while its child's call starts, and the VM charges the child's contract flat over the call's window, so each level adds 9. The VM's own count for r7's body is 2,782, within the 2,783 left to the program. `decoder-headroom=9` does not change it, since admission control does not place that pair.
- **With `factory-supply` (the ledger's recipe), on the closure supply machines (`Resource/Inputs/Closure_supply/`):** **`RESOURCE_VALIDATED`.**
  - **On `GE2021.machine`** (the owner's closure machine: every per-tile service raised by the 28 factories' whole-run load, the paper layout's 19,248,768 qubits): every gadget is admitted, and the run is refused at the root on qubits alone, 22,967,972. The factories' workspace held for the whole run (28 × 142,688 = 3,995,264) does not fit in the paper's layout beside the compiled program.
  - **On `GE2021_qubits.machine`** (the same machine, qubits raised by exactly that workspace to 23,244,032; ours, declared): compiled in 900 s at 9.6 GB, VM `070b95d3`, strict, **842,041,222,388,460 ns (233.9 h), 22,967,972 qubits**.
  - Against the stored row ×0.685 (−31.5%); against the paper's 5.05 h, still ×46.3.
  - Under supply, the compile takes 15 minutes against 69 without it: K5's time is almost all `relocUmaChainRev` under the stored factory model.
  - **After the main merge (6e1efd006), the same recipe and machine:** the QEC stage is `09af63b3` (before: `d1f05679`); it adds 14 `source` lines, as logical readouts now read the whole block. The listing `ee31869d` compiled in 1,986 s at 9.2 GB. VM `3e1d8ee4`, strict: `RESOURCE_VALIDATED`, 866,988,541,590,344 ns (240.83 h), 22,967,972 qubits (VM 509 s, 5.8 GB).
  - **With main's readout fix 33231d593** (on the lane head 25bcfef3d; the fix is not yet on `closure/missing-features`): the QEC stage is unchanged (`09af63b3`). The listing `649af418` compiled in 1,111 s at 8.7 GB. VM `3e1d8ee4`, strict: **`RESOURCE_VALIDATED`, 866,400,793,145,876 ns (240.67 h), 22,967,972 qubits** (VM 607 s, 5.3 GB). Its `source_record_reads` is "checked": every read of a source record follows a write.
  - On `0a2ebfcc` the same listing is `RESOURCE_VALIDATED`, its verdict identical in every field but `cpu_seconds` and paths (VM 631 s, 5.3 GB).
  - That is +2.9% against 233.90 h. Against the stored row it is ×0.705 (−29.5%); against the paper's 5.05 h, ×47.7.
  - Two commits on main account for the change, found on a one-gadget cut (the stage's header and `cxCascade__s38`, title machine, stored options; a few seconds a compile):
    - 39e95f646 (hook-safe round ladders, a soundness fix) lengthens each surface round from 1,075 to 1,125 ns (+4.7%). Each merge CNOT gains 2,700 ns (2 merges × 27 rounds × 50 ns); the gadgets on the hot path grow by 2.8% to 3.4%. That is the whole +2.9%.
    - efe1fac5c (a destructive logical readout measures the whole block) serialized loops of independent merge CNOTs: `cxCascade__s38` went from 167,850 to 6,378,300 ns on the cut. 33231d593 writes the rest of the block as loops and brings it back to 167,850 ns. In the program, `cxCascade__s2048` goes 1.60 → 196.7 → 1.65 ms and `accYSwapG__s2048` 4.8 → 590.1 → 4.9 ms. The serialization cost GidneyEkera2021 0.16 h.
- **F24 (`rank-copies`), ablation at the paper point:** the validated recipe without `rank-copies` (QEC md5 `5ce93cc3`) runs 270.47 h, against 233.90 h with it, so `rank-copies` removes 13.5%.
  - On compiler 744e75475 (listing `cc0bf4a6`, contract 973,695,258,367,523 ns), VM `070b95d3` refused the listing by 1 ns at a call of `gIdealIQFTRead` (`CALL_SPAN`, line 147,330).
  - On the merged compiler (7bd9c33d5, with b00d4a233's pad, #34), the QEC stage is byte-identical. The listing (`73229bfc`, 1,079 s, 9.5 GB) is **`RESOURCE_VALIDATED` on `3e1d8ee4`, 973,693,513,078,491 ns (270.47 h), 22,934,087 qubits** (VM 659 s, 5.4 GB). The 233.90 h with `rank-copies` is on 744e75475 and `070b95d3`. It is recompiled once after the main merge.
- **F08 (the lookup node), a fold measured on a scratch copy:** toggle 1 folded into child 1's products, with both toggles dropped. Alternate levels only: folding every level widens the products by one qubit a level.
  - `rank-copies` cannot split the folded node and its variant, which call each other, so both were unrolled by depth by hand.
  - The control (the same unrolling, no fold) compiles to 248.82 h.
  - In the folded program, the variant's toggles carry a two-qubit control, and neither the fused-CNOT matcher nor `toggle-fold` takes it: fused CNOT blocks fall from 43 to 23, and `toggle-fold` fires 0 times instead of 10. The compile exceeds 14 GB (the control's peak is 9.5 GB), so it has no figure on this computer.
  - **Finding:** the paper's 13.5 µs step rests on its d/2-cadence layout (F20, F21, F24): the rest of the node's span is each surgery's own window, decode and serial merge. Folding its Cliffords would remove a few per cent at most, once those three compiler pieces exist.
- **Stored verdicts:**
  - PaperPoint 341.6 h, GidneyEkera2021Fixed PaperPoint 117.0 h and `ge2021_point_d31` 397.6 h are `RESOURCE_VALIDATED` on `3e1d8ee4` at their stored figures. `verify` and `verify --rerun` pass on each (77e77a6e3, 7f7ca6f31, d29faf069).
  - The three again on `0a2ebfcc` (9 November), here: each verdict equal to the stored one in every field but `cpu_seconds`, paths and provenance, the VM's work counters included; installed (`install-paper --replace`, `install` for the d31 point), and `verify --rerun` passes on each. VM 324 s at 4.9 GB, 730 s at 6.6 GB, 475 s at 6.3 GB.
  - 73 Sensitivity points on `3e1d8ee4`: 69 `RESOURCE_VALIDATED` and 4 reproducing their stored refusals, every verdict equal to the stored one. 69 add the new report field `source_record_reads`, which reports and refuses nothing. VM time 6.4 h, peak 4.95 GB a point. The owner decided (2 November) to restore each listing from git at `e4d8062db`.
  - The 73 again on `0a2ebfcc` (9 November), restored and run the same way: every verdict equal to the stored one, the VM's work counters included; each installed compact and passing `verify`. VM time 22,610 s, peak 4.95 GB a point.
  - Four Sensitivity points are compile-time refusals with no listing, so they have no VM verdict to rerun: `classical_bandwidth_13900000`, `decoders_9493`, `decoders_9600`, `gates_in_flight_x0.76`. GidneyEkera2021Fixed's four `Steps/*` records hold no listings.

### Beverland2022

- **Stored verdict:** `RESOURCE_VALIDATED` on `3e1d8ee4` at the stored figures, 11,863.8 h and 3,124,970 qubits (1ffa978ba). Its `source_record_reads` is "not shown written", at most 3,075 bits.
- **QEC stage:** today's compiler does not reproduce the installed stage from its recorded recipe (`1da8fa39` against `6d6bcdcc`; the record says it came from a codex branch's `prepare_qec`).
- **Closure options with nothing to fold:** `toggle-fold`, `read-frames` and `merge-batches` find no site in Beverland2022's Pauli-product program. `parallel-copies` starts 8 nests together.
- **Closure recipe:** the stored System recipe plus S, `pipeline-loops`, `independent-decodes`, `factory-supply` on `Assumed/Closure_supply`. Compiler 744e75475, VM `070b95d3` with the stored row's VM settings.

  | Variant | QEC stage | Contract | Qubits | VM |
  |---|---|---:|---:|---|
  | stored row | installed | 11,863.8 h | 3,124,970 | `RESOURCE_VALIDATED` |
  | A | installed | 5,208.7 h | 3,653,982 | stopped at the 17 GB cap after 1,121 s |
  | B | the closure QEC passes | 5,356.3 h | 4,258,397 | refused: `RECORD_NOT_READY` by 2 ns (below) |
  | **B without `software-frames`** | the closure QEC passes | 21,806,302,207,314,862 ns (6,057.3 h) | 3,807,215 (VM) | **`RESOURCE_VALIDATED`** (3,274 s, 14.3 GB) |

  - The validated row is ×0.511 of the stored row (−49%). Against the paper's 17.72 h it is still ×342.
- **`software-frames` on compiler 744e75475: refused.** It would save 12% (5,356.3 h against 6,057.3 h), but the VM refuses the listing at `bvRecycled`'s semiclassical readout loops.
  - #34's one-ns gaps after a ledger-writing loop count as frame slack where trip spans are symbolic table sums.
  - The VM widens a stepped loop trip's table updates by that slack past the next trip's first guard read.
  - Lengthening the trip changed nothing. Delaying its body cut the miss from 2 ns to 1 ns, and the miss then moved to the inner loop. Neither change is kept (#34).
- **`software-frames` on the merged compiler (7bd9c33d5, b00d4a233): no VM verdict on either lane's computer.**
  - The QEC stage is new (`c7f3284b`; f0391c323 changes `reset-read`). The listing `e9ddd039` compiled in 778 s at 9.5 GB, with a contract of 19,282,654,331,262,330 ns (5,356.3 h) and 4,258,397 qubits. Lane mac's computer produced both md5s again.
  - VM `3e1d8ee4`, with the stored row's settings, passed the point where 744e75475's listing was refused (164 s).
  - Here it was killed at the memory floor after 1,653 s at 15.2 GB. On lane mac's 24 GB computer it was stopped at a 20 GB cap after 1,150 s, still growing. Without `software-frames`, the row's VM peaks at 14.3 GB.
  - The closure row stays the validated recipe without `software-frames`, and the post-merge recompile uses that recipe.
- **After the main merge (6e1efd006), without `software-frames`:** the QEC stage is `c7f3284b`, the same as on 7bd9c33d5.
  - The listing `346c4184` compiled in 712 s at 10.0 GB, with a contract of 21,872,248,850,883,838 ns (6,075.6 h) and 4,398,977 qubits at compile. That is +0.30% against the validated row's 6,057.3 h.
  - The VM was not started here, since only 13.1 GB was available. **Lane mac's computer: `RESOURCE_VALIDATED` on `3e1d8ee4`, strict, 21,872,248,850,883,838 ns (6,075.6 h), 3,808,669 qubits**, with the row's VM settings and `--provenance` (#27):

    | Compiler | Listing | Compile | VM | Verdict |
    |---|---|---|---|---|
    | 6e1efd006 (lane mac's eeab42399) | `346c4184`, the same as here | 770 s, 9.5 GB | 2,805 s, 16.4 GB | `RESOURCE_VALIDATED` |
    | with main's readout fix 33231d593 | `0816f1dd` (135,248 → 119,694 lines) | 765 s, 10.2 GB | 2,540 s, 16.4 GB | `RESOURCE_VALIDATED` |

  - Both verdicts give the same runtime, peak and 94 gadget contracts; the fix changes no Beverland2022 timing. `source_record_reads` is "not shown written", at most 2,083 bits, in both.
  - On `0a2ebfcc` the memory guard stopped the VM here after 1,334 s at 13.9 GB (10.8 GB was available): it grew to 6.8 GB, then to 13.9 GB within three minutes. The rerun is for lane mac's computer (#27).
  - Against the pre-merge row (6,057.3 h) it is +0.30%; against the stored row ×0.512; against the paper's 17.72 h, ×343.

### Pinnacle

- **Stored verdict:** `RESOURCE_VALIDATED` on `3e1d8ee4` at the stored figures, 117,618 h and 83,596 qubits (88f24de3a).
  - Its `protocol_findings.read_unwritten` went from 49,599 to 62,533,943,942 bits. That is the new "not shown written" bound of `source_record_reads`; the first such read is `source c[r0] -> pauli_frame_update` in `logicalFrameX_srcc__PinnacleGB254`. It is a report, not a refusal.
- **Closure recipe:** the stored recipe plus S and `late-requests`, compiler 744e75475.
- **Compile:** 194,069 s (54 h) at 13.7 GB peak; listing md5 `dbb7010b`.
  - `qecEntryContract0` alone takes 126,378 s and `pnPrimeStep` 25,578 s, almost all in case-arm placement (`Sysc_lin.exact`).
- **Contract:** 423,424,197,221,884,430 ns, the stored row's plus 122 s. S and `late-requests` remove nothing on Pinnacle.
  - Its gap sits in full-layer extraction (F26), Pauli-based computation (F13) and reaction time (F27), which these options do not touch.
- **Owner (6 November 2026):** no recompile after the main merge.
  - The listing lacks main's two fixes and f0391c323's stores, so its R1 reset-read guards report as not shown written.
- **VM `3e1d8ee4`: no verdict.** With the stored row's settings and `FORMALRV_VM_STRUCTURE_LIMIT=2000000000`, the VM stops with `STRUCTURE_LIMIT` (more than 2,000,000,000 distinct summary nodes) after 28,971 s at 0.88 GB.
  - The stop is at `qecEntryContract0`'s first loop (`for qecSpecial152 < m`, line 188,737). With the stored limit of 500,000,000, VM `070b95d3` stops there too, after 6,321 s and 39 of 93 gadgets.
  - The stored row's whole run visits 62,153,832 summary nodes.
  - In that loop, the listing differs from the stored one by `software-frames`' frame-table updates (`pauli_frame_update table`) and a trip 6 ns longer (4,262,466 ns against 4,262,460).
- **Owner (7 November 2026):** the closure cell is "no VM verdict". It records the compile figure above and this finding. The stored row's validated 117,618 h stays the best figure.
