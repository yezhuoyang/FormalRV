# A yoked block decoded patch by patch: 1,048,000 qubits

No longer the current point: [`../Counterfactual_q1050k_memory_tails/`](../Counterfactual_q1050k_memory_tails/README.md) is this cold `.qec` compiled with the staged
options `memory-tails` and `late-prep` in addition, for 1,050,000 qubits, and judged in the VM's mode
`--memory-tails` (7.29 d, 1,046,643 peak qubits). This point is the last one judged by the VM's default rule.

This is [`../Counterfactual_q1048k_merge_phase/`](../Counterfactual_q1048k_merge_phase/README.md) compiled with
one more option of the staged compiler, `cell-decode` (owner decision 2026-10-12: decode a yoked block patch by
patch, within the VM's design, consistent with the paper and as a general rule; this point was the current one until the same day).
The program, its cold `.qec` and the machine are the same; only the decode jobs of the listing changed.
- **What was charged in excess.** A merge's extraction is decoded block by block, each block one job. The
  yoked block was one job too: ten rounds of its 34,680 inner checks through one 624 bits/µs decoder, 0.57 ms
  after the last round of every copy between cold and hot storage, where a hot patch's last window takes
  20 µs. The block's inner phase is 289 surface patches whose checks share no qubit; the paper assumes a
  reaction time of 10 µs throughout (l.91, l.1223).
- **What changed** (compiler `9544207c`;
  [finding F73](../../../../../../docs/design/QEC_TO_SYS_PASSES.md)).
  - The compiler derives a block's decode cells from its declared checks: runs of consecutive checks, each
    connected through shared qubits, that share no qubit with the other runs (`Code.decode_cells`). With
    `cell-decode` an extraction's decode is one job per parent block and, for a block with cells, one job
    per cell, which reads the cell's bits of every round.
  - Each of these jobs states the window of its own block's rounds (the rounds times the span of the round
    helper that wrote its bits), where a streamed job stated the rounds times the shortest round of the whole
    compile. A cold block's rounds take 2,425 ns and the shortest round 1,075 ns.
  - Nothing is declared by hand and nothing names this code or this paper: a surface patch has no cells, the
    yoked block has none when its outer checks are extracted with it, and its inner phase has 289 of 120
    checks. The VM is unchanged (a decode that reads several bands is its own form), and so is the
    maintenance contract of an idle block.
- **What it gives.** A prime is 31.19 s where it was 32.62 s; a transfer between cold and hot storage takes
  0.24 ms where it took 0.79 ms. The peak is the same.

**Result (VM at `33982b32`).** On 1,048,000 qubits (`local_q1048k.machine`) the listing as compiled is
**validated: 676,820,752,989,379 ns = 7.83 d, 1,047,739 peak qubits**, one factory at a time, 1,298 decoders at the
peak. That is 4.4% less time than the point before, on the same machine: 4.8% over the paper's one million
qubits.

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| record areas proved apart, heavy checks under one route ([`../Counterfactual_q1048k_heavy_route/`](../Counterfactual_q1048k_heavy_route/README.md)) | 8.46 d | 33.68 s | 1,047,739 | 1,048,000 |
| cold merges on the inner check phase ([`../Counterfactual_q1048k_merge_phase/`](../Counterfactual_q1048k_merge_phase/README.md)) | 8.19 d | 32.62 s | 1,047,739 | 1,048,000 |
| this point (a yoked block decoded patch by patch) | **7.83 d** | 31.19 s | **1,047,739** | 1,048,000 |

| Operation | The point before | This point |
|---|---:|---:|
| the decode after the last round of a merge with a cold block | 566 µs (one job of the block) | 20 µs (the hot patch's own job; the block's 289 jobs of 11.9 µs, started 22 ns apart, end with it) |
| decoders a merge with a cold block holds | 53 for the block, 2 for the patch | 289 for the block, 2 for the patch |
| one transfer between cold and hot storage, period | 792,959 ns | 237,190 ns |
| a 6-bit lookup (`lookupPP`) | 45.2 ms | 45.2 ms |
| a 32-bit addition (`gidneyAddNoCarry`) | 24.3 ms | 24.3 ms |

One prime, by kind: lookups 13.26 s, additions 9.92 s, measured fix-ups reserved as taken 4.65 s, phaseups
1.83 s, transfers between cold and hot storage 0.62 s (2.04 s before); 17 times the paper model's 1.832 s.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,298 | 1,550 |
| Classical data, bits/µs | 852,352 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 317,807 | 461,136 |
| Ancilla supply, qubits/µs | 1,365,920 | 1,844,544 |
| Factories | 1 | 6 |

## Status of the figures

- **Cold `.qec`.** The point before's, unchanged:
  [`../Counterfactual_q1048k_merge_phase/Gidney2025.qec/`](../Counterfactual_q1048k_merge_phase/README.md)
  (joined LF md5 `8e295c70`).
- **Proof.** `cell-decode` has no Lean statement. It changes which decode jobs read the syndrome, not what is
  measured: the record check of the listing (L3) tiles every job's bands by the rounds' writes, and the
  demand census (L2) counts the same decoded bits. That a cell may be decoded on its own is the model's
  statement that a decoder's job is a set of checks on qubits no other job's checks touch, as for two
  blocks; the cells are computed from the declared checks. The rest is the point before's.
- **Decoders.** A cell's job is charged by the VM's rule for a streamed decode: its last window of ten
  rounds, 1,200 bits, takes 11.9 µs, and the block's windows arrive every 24.25 µs (ten rounds of 2,425 ns),
  so one decoder keeps pace. Stated against the shortest round of the compile (1,075 ns, the hot patch's)
  the same job was charged two decoders; that listing (md5 `bb6371f4`) the VM refused, with 1,587 decoders
  reserved of 1,550. The window a job states is the compiler's claim, as for every streamed decode: the VM
  checks only that it lies inside the decode's frame. In this listing the 13 rounds loops of the merges with
  a cold block run their trips 2,425 ns apart, the span of the block's round, and none of them is among the
  loops the compiler's trip-order check leaves open (those are fan ladders, program loops and transfer
  loops).
- **Compile.** The staged compiler at `9544207c`, at the instance `../Instance/rsa2048.inputs`, with the point
  before's option list and `cell-decode`, in one pass (about 3 min, 2 GB under
  `FORMALRV_HEAP_BUDGET_MB=1600`). The staged checkers: C2 0 unverified (35,928 helper checks, 151 merges);
  C4c as at the point before; C5 37,458 separations, 0 not proved; C6 2,137 scheduled segments within every
  machine service, 1,348,729 trip pairs examined, 29 loops not compared, 129 left to the VM as before,
  0 not proved; L3 1,381 decode bands tiled exactly by writes (811 at the point before), 0 not tiled, 4,665
  decodes proved to start after their writes, 0 open.
- **VM.** The VM of record `33982b32`, run with `OCAMLRUNPARAM=s=8M,o=60` (about 8 GB; the verdict does not
  depend on it). The round-block check's verdict, carried conjuncts and streamed decodes: as at
  [`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1048k.machine` | the point before's machine, unchanged | `9332e865a42bb9c26cfc1c67969cf67d` |
| `Gidney2025.sysprog/` | the listing as compiled | `f430f4ea5fa896c03fc191a9008b339a` |
| `vm_local_q1048k_33982b32.json` | the VM's verdict: `RESOURCE_VALIDATED` | |

The cold `.qec` is `../Counterfactual_q1048k_merge_phase/Gidney2025.qec/`; `gadgets.sysspec` is
`../Counterfactual_q1051k_ws/`'s; the instance is `../Instance/rsa2048.inputs` (md5
`93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the VM's `--inputs` alike. Read stage
folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws`,
`P=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_merge_phase` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_cell_decode`. Use LF-exact inputs.

1. **The cold `.qec`**: step 1 of `Counterfactual_q1048k_merge_phase`, or `join $P/Gidney2025.qec cold.qec`.

2. **The listing** (about 3 min, 2 GB), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository; the option list is the point before's with one more:

       qec_sys_staged cold.qec --machine $F/local_q1048k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt <PaperMachine_q1M's list up to program-room>,stream-decodes,prompt-releases,frame-order,heavy-route,cell-decode

3. **The VM verdict** (about 6 min, 8 GB with `o=60`; 10 GB without):

       OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
         FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 resource_vm.exe g25.sysprog --json --validate-resources --inputs $N

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
