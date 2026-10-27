# Cold merges on the inner check phase: 1,048,000 qubits

No longer the current point: [`../Counterfactual_q1048k_cell_decode/`](../Counterfactual_q1048k_cell_decode/README.md) is this cold `.qec` on the same machine,
compiled with the staged option `cell-decode` in addition (7.83 d, the same peak).

This is [`../Counterfactual_q1048k_heavy_route/`](../Counterfactual_q1048k_heavy_route/README.md) with the cold
`.qec` lowered with one more option of `prepare_qec`, `merge-phase` (owner decision 2026-10-12, "take what is
consistent with the paper": this point was the current one until the same day). The program, the machine, the staged compiler and
its option list are the same.
- **What was charged in excess.** The yoked block declares two check phases: its 34,680 inner checks every
  round, and its 95 outer (yoke) checks every 4,444 rounds. A merge's extraction measured every check of every
  parent block in each of its rounds, so each of the 44 rounds of a copy between cold and hot storage ran the
  yokes too. The paper has the streaming "interleaved with the required yoke checks" (l.1178–1179), not a
  full yoke measurement in every round of a copy.
- **What changed** (compiler `41e64be7`;
  [the cold-storage design, section 6](../../../../../../docs/design/YOKED_COLD_STORAGE_PROPOSAL.md),
  [finding F72](../../../../../../docs/design/QEC_TO_SYS_PASSES.md)). A merge's extraction may select a check
  phase: a parent whose code declares phases is extracted in that phase, a parent whose code declares none in
  full. With `merge-phase` the lowering selects the phase of period one. In this `.qec` the 13 merges with a
  cold block say `phase=inner`; their rounds call the block's inner round helper and the hot patch's whole
  helper. The outer checks stay where the block's declaration puts them, on the maintenance service's
  schedule, as for an idle block.
- **What it gives.** A prime is 32.62 s where it was 33.68 s; a round of a cold merge takes 2,425 ns where it
  took 11,775 ns. The peak and the service reservations are the same.

**Result (VM at `33982b32`).** On 1,048,000 qubits (`local_q1048k.machine`) the listing as compiled is
**validated: 707,791,297,846,569 ns = 8.19 d, 1,047,739 peak qubits**, one factory at a time, 1,144 decoders
at the peak. That is 3.1% less time than the point before, on the same machine: 4.8% over the paper's one
million qubits.

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| dead blocks read out ([`../Counterfactual_q1048k_reset_read/`](../Counterfactual_q1048k_reset_read/README.md)) | 10.60 d | 42.21 s | 1,047,739 | 1,048,000 |
| record areas proved apart, heavy checks under one route ([`../Counterfactual_q1048k_heavy_route/`](../Counterfactual_q1048k_heavy_route/README.md)) | 8.46 d | 33.68 s | 1,047,739 | 1,048,000 |
| this point (cold merges on the inner check phase) | **8.19 d** | 32.62 s | **1,047,739** | 1,048,000 |

| Operation | The point before | This point |
|---|---:|---:|
| one round of a merge with a cold block | 11,775 ns | 2,425 ns |
| one transfer between cold and hot storage, period | 1,205,881 ns | 792,959 ns |
| a 6-bit lookup (`lookupPP`) | 45.2 ms | 45.2 ms |
| a 32-bit addition (`gidneyAddNoCarry`) | 24.3 ms | 24.3 ms |

One prime, by kind: lookups 13.26 s, additions 9.92 s, measured fix-ups reserved as taken 4.65 s, transfers
between cold and hot storage 2.04 s (3.11 s before), phaseups 1.83 s; 18 times the paper model's 1.832 s. Of a
transfer's 0.79 ms, 0.11 ms are the 44 rounds and 0.57 ms the last decode window, ten rounds of the block's
35,304 syndrome bits through one 624 bits/µs decoder: our decoder model, where the paper assumes a reaction
time of 10 µs.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,144 | 1,550 |
| Classical data, bits/µs | 852,352 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 317,807 | 461,136 |
| Ancilla supply, qubits/µs | 1,365,920 | 1,844,544 |
| Factories | 1 | 6 |

## Status of the figures

- **Cold `.qec`.** `Gidney2025.qec/` here (joined LF md5 `8e295c70`): `prepare_qec` at `41e64be7` on the
  committed `.qppm`, with the recipe of [`../Counterfactual_q1048k_reset_read/`](../Counterfactual_q1048k_reset_read/README.md)
  and `--opt merge-phase`. It differs from that point's `.qec` in the 13 extractions of merges with a cold
  block (`phase=inner`, a syndrome band of 44 × 35,304 bits instead of 44 × 35,399) and in the offsets after
  them.
- **Proof.** A phased merge extraction has no Lean statement (the Lean `.qec` syntax has a code block's phases
  and no phase selector on an extraction). It measures, in every round, every check the block's declaration
  schedules every round; that the yokes at their declared period suffice during a copy is the paper's
  assumption (l.1178–1179), taken here as the code's declaration takes it for an idle block. The rest is the
  point before's: `frame-order`, `heavy-route` and `reset-read` have no Lean statement either.
- **Compile.** The staged compiler at `41e64be7`, at the instance `../Instance/rsa2048.inputs`, with the point
  before's option list, in one pass (about 2.5 min, 2.4 GB). The staged checkers: C2 0 unverified (35,928
  helper checks, 151 merges; the outer phase's 95 checks in a helper compiled for the maintenance contract
  only); C4c 4,816 `.qec` bands, 362 `.qec` areas handed to gadgets, 421 bands of compiler-added units, 374
  areas handed on; C5 37,458 separations, 0 not proved; C6 1,323,561 trip pairs examined, 29 loops
  not compared, 129 left to the VM, 0 not proved; L1 35,928 round-helper checks of the listing measure their
  declared rows; L2: the listing's rounds equal the `.qec`'s demand, the merges' by each parent's phase.
- **VM.** The VM of record `33982b32`, run with `OCAMLRUNPARAM=s=8M,o=60` (about 8 GB, 5.5 min; the verdict
  does not depend on it). The round-block check's verdict, carried conjuncts and streamed decodes: as at
  [`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `Gidney2025.qec/` | the cold `.qec` with `merge-phase` | `8e295c70b0f69ca97470197d784d1180` |
| `local_q1048k.machine` | the point before's machine, unchanged | `9332e865a42bb9c26cfc1c67969cf67d` |
| `Gidney2025.sysprog/` | the listing as compiled | `acf8deb0a0b6f744fe0bbc22a782b62e` |
| `vm_local_q1048k_33982b32.json` | the VM's verdict: `RESOURCE_VALIDATED` | |

`spec.args` is `../Counterfactual_q1055k_local/`'s; `yoked_ws.qec/`, `gidney2025.layout` and
`gadgets.sysspec` are `../Counterfactual_q1051k_ws/`'s; the instance is `../Instance/rsa2048.inputs` (md5
`93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the VM's `--inputs` alike. Read stage
folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws`,
`L=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_merge_phase`. Use LF-exact inputs.

1. **The cold `.qec`** (about 2.5 min, 0.7 GB): step 1 of `Counterfactual_q1048k_reset_read` with one more
   option.

       prepare_qec <(join FormalRV/Audit/Gidney2025/Gidney2025.qppm) --code surface --distance 25 \
         --layout $W/gidney2025.layout --codes-from <(join $W/yoked_ws.qec) $(cat $L/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout \
         --opt family-extents --opt gadget-read --opt reset-read --opt merge-phase --requires -o cold.qec

2. **The listing** (about 2.5 min, 2.4 GB), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository; the option list is the point before's:

       qec_sys_staged cold.qec --machine $F/local_q1048k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt <PaperMachine_q1M's list up to program-room>,stream-decodes,prompt-releases,frame-order,heavy-route

3. **The VM verdict** (about 5.5 min, 8 GB with `o=60`; 10 GB without):

       OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
         FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 resource_vm.exe g25.sysprog --json --validate-resources --inputs $N

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
