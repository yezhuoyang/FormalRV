# Record areas proved apart, heavy checks under one route: 1,048,000 qubits

No longer the current point: [`../Counterfactual_q1048k_merge_phase/`](../Counterfactual_q1048k_merge_phase/README.md) is this recipe on the same machine with the cold
`.qec` lowered with `merge-phase` (8.19 d, the same peak).

This is [`../Counterfactual_q1048k_reset_read/`](../Counterfactual_q1048k_reset_read/README.md) compiled with
two more options of the staged compiler, `frame-order` and `heavy-route` (owner decision 2026-10-12: this point
was the current one until the same day). The program, its cold `.qec` and the machine are the same; only the schedule changed.
- **What was wrong.** Twice the scheduler ran things one after another that are independent.
  - A unit's records are in two areas: the records the `.qec` names and the records the compiler adds (a
    merge's joint outcome, a split's, a cat's bits). The allocation puts the second area above the first, so
    they never share a cell, but the scheduler could not prove it where a `.qec` offset is a product of a
    formal and a loop index, as in the lookup's power product. Every compiler-added record written in such a
    loop then waited for the `.qec` records of the trips before, and the three merges of each AND of a
    lookup ran in a row.
  - Each transfer between cold and hot storage runs 44 rounds of the whole yoked block. The block's round is
    too large for one route of this machine (69,744 qubits against 12,168), so each check's ladder had its
    own route, and a qubit is in one live route at a time: the 62 yoke checks of 176 sites ran in four
    classes, one after the other, and the round took 37,325 ns.
- **What changed** (compiler `c8f65afa`, `2bc7b0d5`, `97c134b2`;
  [passes document, findings F70 and F71](../../../../../../docs/design/QEC_TO_SYS_PASSES.md)).
  - `frame-order`: a compile-time check (C4c) proves, for every run of every unit, that its `.qec` records
    lie inside its `.qec` area and that its compiler-added area starts at or above that area's end; anything
    not proved refuses the compile. Only then does the scheduler take a `.qec` record and a compiler-added
    record as apart. In this program the check proves 4,816 `.qec` bands, 362 `.qec` areas handed to gadgets,
    421 bands of compiler-added units and 374 areas handed on.
  - `heavy-route`: a round too large for one route runs its checks of more than 16 sites after the others,
    under one route, their ladders packed step by step. The same checks are measured in every round; C2
    checks the round against every declared row, and L1 checks the timed round of the listing.
  - Without the two options the compiler prints what it printed.
- **What it gives.** A prime is 33.68 s where it was 42.21 s: `frame-order` takes it to 36.57 s, `heavy-route`
  to 33.68 s. The peak is the same.

**Result (VM at `33982b32`).** On 1,048,000 qubits (`local_q1048k.machine`) the listing as compiled is
**validated: 730,802,145,689,749 ns = 8.46 d, 1,047,739 peak qubits**, one factory at a time, 1,144 decoders
at the peak. That is 20.2% less time than the point before, on the same machine: 4.8% over the paper's one
million qubits.

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| releases not moved late ([`../Counterfactual_q1048k_prompt_releases/`](../Counterfactual_q1048k_prompt_releases/README.md)) | 14.68 d | 58.47 s | 1,047,739 | 1,048,000 |
| dead blocks read out ([`../Counterfactual_q1048k_reset_read/`](../Counterfactual_q1048k_reset_read/README.md)) | 10.60 d | 42.21 s | 1,047,739 | 1,048,000 |
| with `frame-order` alone (listing `12685199`, compile only, not installed) | | 36.57 s | | 1,048,000 |
| this point (`frame-order` and `heavy-route`) | **8.46 d** | 33.68 s | **1,047,739** | 1,048,000 |

| Operation | The point before | This point |
|---|---:|---:|
| a 6-bit lookup (`lookupPP`) | 59.1 ms | 45.2 ms |
| its power product (`powerProduct`) | 21.2 ms | 14.2 ms |
| its release (`powerProductRelease`) | 15.7 ms | 10.1 ms |
| a 32-bit addition (`gidneyAddNoCarry`) | 24.3 ms | 24.3 ms |
| one round of the yoked block | 37,325 ns | 11,775 ns |
| one transfer between cold and hot storage, period | 2,330,081 ns | 1,205,881 ns |

One prime, by kind: lookups 13.26 s, additions 9.92 s, measured fix-ups reserved as taken 4.65 s, transfers
between cold and hot storage 3.11 s (5.99 s before), phaseups 1.83 s; 18 times the paper model's 1.832 s (23
times before). What is left of a transfer: 44 rounds at 11.8 µs (0.52 ms) and 0.57 ms for the last decode
window, ten rounds of the block's 35,399 syndrome bits through one 624 bits/µs decoder.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,144 | 1,550 |
| Classical data, bits/µs | 852,352 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 317,807 | 461,136 |
| Ancilla supply, qubits/µs | 1,365,920 | 1,844,544 |
| Factories | 1 | 6 |

## Status of the figures

- **Cold `.qec`.** The point before's, unchanged:
  [`../Counterfactual_q1048k_reset_read/Gidney2025.qec/`](../Counterfactual_q1048k_reset_read/README.md)
  (joined LF md5 `ae8b49ad`).
- **Proof.** Neither option has a Lean statement. `frame-order` rests on the OCaml check C4c, which refuses
  the compile on anything it does not prove, and on the allocation rule that a unit's compiler-added records
  are at its area's base plus naturals. `heavy-route` changes the order of a round's gates only; C2 and L1
  check that the round measures every declared check. The lowering's status is the point before's
  (`reset-read` has no Lean pass).
- **Compile.** The staged compiler at `97c134b2`, at the instance `../Instance/rsa2048.inputs`, with the point
  before's option list and `frame-order,heavy-route`, in one pass (about 3 min, 2.4 GB). The staged checkers: C2 0
  unverified (36,023 helper checks, 151 merges); C4c as above; C5 37,553 separations, 0 not proved; C6
  1,323,561 trip pairs examined, 29 loops not compared, 129 left to the VM (178 at the point before), 0
  not proved; L1 36,023 round-helper checks of the listing measure their declared rows; the round-block check:
  171 data calls inside the hot family's extent and 215 logical-ancilla calls on a block the calling gadget
  holds, 0 not proved.
- **VM.** The VM of record `33982b32`, run with `OCAMLRUNPARAM=s=8M,o=60` (a tighter collector, about 8 GB
  and 335 s instead of 10 GB and 324 s; the verdict does not depend on it). The round-block check's verdict,
  carried conjuncts and streamed decodes: as at
  [`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1048k.machine` | the point before's machine, unchanged | `9332e865a42bb9c26cfc1c67969cf67d` |
| `Gidney2025.sysprog/` | the listing as compiled | `094b6dad479b6ba8605dc23cd0176f50` |
| `vm_local_q1048k_33982b32.json` | the VM's verdict: `RESOURCE_VALIDATED` | |

The cold `.qec` is `../Counterfactual_q1048k_reset_read/Gidney2025.qec/`; `gadgets.sysspec` is
`../Counterfactual_q1051k_ws/`'s; the instance is `../Instance/rsa2048.inputs` (md5
`93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the VM's `--inputs` alike. Read stage
folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws`,
`P=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_reset_read` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_heavy_route`. Use LF-exact inputs.

1. **The cold `.qec`**: step 1 of `Counterfactual_q1048k_reset_read`, or `join $P/Gidney2025.qec cold.qec`.

2. **The listing** (about 3 min, 2.4 GB), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository; the option list is the point before's with two more:

       qec_sys_staged cold.qec --machine $F/local_q1048k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt <PaperMachine_q1M's list up to program-room>,stream-decodes,prompt-releases,frame-order,heavy-route

3. **The VM verdict** (about 6 min, 8 GB with `o=60`; 5.5 min and 10 GB without):

       OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
         FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 resource_vm.exe g25.sysprog --json --validate-resources --inputs $N

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
