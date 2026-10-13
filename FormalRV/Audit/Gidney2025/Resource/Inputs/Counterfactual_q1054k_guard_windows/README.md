# Lookups whose steps overlap, a factory's tiles counted once: 1,054,000 qubits (current point)

This is [`../Counterfactual_q1050k_memory_tails/`](../Counterfactual_q1050k_memory_tails/README.md) with a
corrected factory contract and two more options of the staged compiler, `wide-loops` and `guard-windows`, on
a machine of 1,054,000 qubits, judged by the VM in its mode `--memory-tails`. Owner decision 2026-10-13: apply
the correction and let the lookups' ANDs overlap. `guard-windows` was added the same day under the owner's
standing brief for this audit (close the runtime gap with changes of the compiler that are not specific to
one paper); it was not decided on its own. This point is the current one. The program is the same; the cold
`.qec` is the point before's with its carried preconditions under the lowered names (`placed-requires`,
owner decision 2026-10-13: twelve `requires` lines, no other byte), and the listing compiled from it is the
same bytes as from the one before. The compilation was reviewed on 2026-10-13 (the section "Review" below).
- **What was charged in excess.**
  - *The factory's output tiles, twice.* The factory contracts gave the factory's whole footprint as
    workspace: the paper's 3 × 4 tiles for a CCZ factory (l.1171, l.1186) and, for the AutoCCZ contract of
    ours, six more for the routing pairs. A listing requests the output blocks before the state and holds
    them, maintained, for the 150 µs the factory works; in the paper the state is inside the factory's area
    until it leaves (l.1580). So nine tiles of every AutoCCZ in production were counted twice: 11,241 qubits.
  - *Every AND of a lookup waited for its own state.* The AND of a power product is 496 scheduler items; the
    compiler overlaps a loop's trips only when a trip is at most 256 items. So the ANDs ran one after
    another, each 215 µs, 150 µs of it the wait for a magic state. The paper's six factories run
    continuously (l.1192).
  - *Every correction of a lookup's release waited for the one before.* The release of a power product
    measures each product and, when the outcome is 1, applies a CZ to the product below it and the address
    qubit of its level: a guarded block of 138 µs that touches the address qubit, which every product of the
    level shares, for its last 65 µs. The compiler took a guarded block as touching all its qubits for its
    whole length, so the corrections of a level ran every 138 µs.
- **What changed.**
  - **The factory contracts** (`8b6fdeb0`): the workspace is the factory's tiles without the tiles its output
    lands on, 12,168 qubits (nine tiles) for both `factory_ccz` and `factory_autoccz`; 16,224 and 24,336
    before. Their `gates`, `decoders` and `classical_data_bandwidth` are still those of every tile.
  - **`wide-loops`** ([finding F77](../../../../../../docs/design/QEC_TO_SYS_PASSES.md)): the compiler
    overlaps the trips of a loop whose trip is up to 1,024 items. The ANDs of a power product now start
    every 107,725 ns, two factories at a time.
  - **`guard-windows`** (compiler `923ab877`; finding F78): a guarded block has, for each block of qubits it
    touches, the window in which it touches it, as a call has. The corrections of a release now start every
    65,200 ns.
- **What it gives.** A prime is 24.63 s where it was 29.03 s; a 6-bit lookup 34.9 ms where it was 45.2 ms.
  The peak is 7,024 qubits higher, in the lookups, where two factories work at once; an addition peaks
  12,168 qubits lower than before.

**Result (VM at `3b077728`, mode `--memory-tails`).** On 1,054,000 qubits (`local_q1054k.machine`) the listing as
compiled is **validated: 534,510,582,881,367 ns = 6.19 d, 1,053,667 peak qubits**, two factories at a time, 1,298
decoders at the peak. That is 15.1% less time than the point before; the machine is 5.4% over the paper's one
million qubits.

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| a yoked block decoded patch by patch ([`../Counterfactual_q1048k_cell_decode/`](../Counterfactual_q1048k_cell_decode/README.md)), by the VM's default rule | 7.83 d | 31.19 s | 1,047,739 | 1,048,000 |
| adder cells that overlap ([`../Counterfactual_q1050k_memory_tails/`](../Counterfactual_q1050k_memory_tails/README.md)) | 7.29 d | 29.03 s | 1,046,643 | 1,050,000 |
| this point (lookup ANDs and release corrections that overlap, the factory's tiles counted once) | **6.19 d** | 24.63 s | **1,053,667** | 1,054,000 |

Each operation below was cut from the listing with everything it reaches and judged alone by the VM in the
mode, at the point before and at this point. The whole program's verdict is the one above.

| Operation, alone | The point before | This point | Peak qubits, this point |
|---|---:|---:|---:|
| a 6-bit power product (`powerProduct`) | 14,186,944 ns | 8,585,244 ns | 1,053,667 |
| a 6-bit lookup of 22 bits (`lookupPP`) | 45,182,008 ns | 34,913,226 ns | 1,053,667 |
| a 5-bit lookup of 34 bits | 23,507,774 ns | 18,821,590 ns | 1,053,667 |
| a step of loop 3 | 69,297,002 ns | 59,026,120 ns | 1,053,667 |
| a step of loop 4 | 127,571,542 ns | 115,692,700 ns | 1,053,667 |
| a step of unloop 3 | 159,331,266 ns | 134,223,338 ns | 1,053,667 |
| a step of loop 2 (31 bits) | 39,864,679 ns | 39,861,679 ns | 1,034,475 |
| a step of unloop 2 (21 bits) | 27,480,915 ns | 27,478,915 ns | 1,034,475 |
| a 33-bit addition (`gidneyAddNoCarry`) | 20,525,866 ns | 20,525,866 ns | 1,034,475 |
| the X readout of 32 bits (`mxDescending`) | 1,171,195 ns | 1,171,195 ns | 1,034,637 |

With the corrected contracts and `wide-loops` only, the same cold `.qec` compiles to a prime of 26.75 s and a
6-bit lookup of 39.5 ms; its operations validate alone at the same peaks, and the whole program was not run
on it.

One prime, by kind: lookups 9.93 s (13.24 s before), additions 8.18 s, measured fix-ups reserved as taken
3.66 s, phaseups 1.49 s, transfers between cold and hot storage 0.62 s; 13 times the paper model's 1.832 s.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,298 | 1,550 |
| Classical data, bits/µs | 870,274 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 328,833 | 461,136 |
| Ancilla supply, qubits/µs | 1,387,196 | 1,844,544 |
| Factories | 2 | 6 |

## Status of the figures

- **The verdict is taken in a mode**, as the point before's: `--memory-tails`, in which a loop trip in flight
  is charged what it still holds (`docs/design/VM_PEAK_STAIRCASE.md` §9). The VM's default rule refuses this
  listing.
- **The contract correction is a decision, not a measurement.** It rests on reading the paper's 3 × 4 area as
  containing the factory's output until the state leaves it. The six tiles of the routing pairs are ours
  (owner decision 2026-10-09); with the correction an AutoCCZ in production holds eighteen tiles in all, nine
  as workspace and nine as its output blocks, where it held twenty-seven. The points before this one keep
  their own machine files and were judged with the old contract.
- **The machine.** `local_q1054k.machine` is the point before's with `qubits: 1054000` and the two
  `workspace_qubits`. The scheduler counts the ancillas a unit requests and not the maintenance of a held
  patch, so the compiler overlaps the ANDs two at a time whatever machine it is given; the machine is sized
  by the peak the VM measures.
- **Cold `.qec`.** `Gidney2025.qec/` here (joined LF md5 `a6fb7ae5`): `prepare_qec` at `bd7700ee` with the
  recipe of [`../Counterfactual_q1048k_merge_phase/`](../Counterfactual_q1048k_merge_phase/README.md) and
  `--opt placed-requires`. It differs from that point's `.qec` (`8e295c70`) in twelve `requires` lines, in
  which a spec's placement variable `base` is now the lowered gadget's data base `rv_database`, and in
  nothing else. The listing of record was compiled from `8e295c70` by the compiler at `923ab877`; compiled
  from this `.qec` by the compiler at `20156097` it is the same bytes.
- **Proof.** `wide-loops` and `guard-windows` have no Lean statement. The first raises a bound on what the
  compiler's loop pipeliner looks at; the second gives it a shorter interval for a guarded block's use of a
  qubit block. The order of the trips they overlap is not taken from either. The compiler's own check reads
  the listing operation by operation: it examined 1,387,859 pairs of operations of two trips that overlap in
  time or may share a cell, and none is left not proved. It cannot compare 23 loops whose trips may overlap
  (under Compile, below); the order of those is judged by the VM alone, and the section "Review" shows that
  the VM does judge it.
- **Compile.** The staged compiler at `20156097` (`923ab877` with the review's corrections of the trip check
  and of the windows, `0702a47d` and `20156097`; the listing is the same bytes from both), at the instance
  `../Instance/rsa2048.inputs`,
  with the point before's option list, `wide-loops` and `guard-windows`, in one pass (about 4 min, 2 GB
  under `FORMALRV_HEAP_BUDGET_MB=1600`). The staged checkers: C2 0 unverified (35,928 helper checks, 151
  merges); C5 37,458 separations, 0 not proved; C6 2,141 scheduled segments within every machine service;
  C6 trips 1,387,859 pairs examined, 0 not proved, 41 loops not compared, of which 23 have trips that are not
  proved to run one after another and are left to the VM. The compiler at `923ab877` printed 29 and 14: it
  passed over nine loops without a word (finding F79), among them the adder cells' loop. Two of the 23 are
  loops of the QFT measurement whose guarded corrections `guard-windows` overlaps by 17 µs. The point before
  also listed 117 pairs of operations on a shared block; the check now proves them, because it reads the
  ranges of the loops around the one it compares. L3 1,381 decode bands tiled exactly by writes, 0 not
  tiled, 4,665 decodes proved to start after their writes, 0 open.
- **VM.** The VM at `3b077728` (the commit of its source), run with `--memory-tails` and
  `OCAMLRUNPARAM=s=8M,o=60` (about 6 GB, 6.5 min; the verdict does not depend on it). The round-block check's
  verdict, carried conjuncts and streamed decodes: as at
  [`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md).

## Review (2026-10-13)

Owner's brief of 2026-10-13: stop optimising, review the compilation, make sure the results are sound. Three
independent readers were each told to break one part (the compiler's trip check; the windows of
`guard-windows`; the options `heavy-route`, `cell-decode`, `stream-decodes`, `merge-phase` and the round-block
check), and a fourth the fixes themselves. Nothing found moves a byte of the listing or the verdict. The whole account, with what the verdict
takes as given, is in the
[ledger](../../Reports/FAITHFULNESS_LEDGER.md#review-of-the-compilation-2026-10-13-formalrv-ba).

- **The artifacts reproduce** from the committed `.prog`: the `.qppm` (3,271 lines, identical), this folder's
  cold `.qec` and this folder's listing, byte for byte.
- **The last three points run the same operations.** The VM's verdicts at 7.83 d, 7.29 d and 6.19 d count the
  same 5,445,003,573,965,249 instructions and 1,035,032,644,774 calls: `memory-tails`, `late-prep`, `wide-loops`
  and `guard-windows` move start times and nothing else.
- **Two holes in the compiler's checks were found and fixed** (findings F79 and F80; `0702a47d`): the trip
  check passed over loops it could not read, among them the adder cells' loop, and a window could end before
  the last use of its cells. The fourth reader found that the window fix had itself made one case narrower
  (a guard's entry that only its selector meets), and an older weakness of the trip check (the proof of one
  declared-step loop vouched for another of the same name and step); both are repaired in `20156097`. The
  listing is the same bytes at each step.
- **`reset-read` proves its side condition** (`bd7700ee`): four applications in this program, four proved.
- **The carried preconditions hold at the instance**: 1,016 conjuncts hold, none fails, 41 are not decided
  (`check_qec_requires`; the ledger lists the 41).

**The loops whose order across trips the VM alone judges.** The compiler's trip check cannot compare 23 loops
whose trips it does not prove to run one after another. For each, the period was shortened by hand in a cut
of the listing and the VM (`3b077728`, `--memory-tails`) judged the mutant. Where the compiler overlaps the
trips, the least period the VM validates was found by bisection; elsewhere the period was divided by 2, 4, 8,
… until the VM refused.

| Unit, loop index | What its trips are | Period in the listing | The VM's answer |
|---|---|---:|---|
| `gidneyForwardProp`, `qecSpecial42` | the adder's forward cells | 288,510 ns | validates down to 288,235 ns, refused at 288,234 (`LOOP_BORROW_OVERLAP`) |
| `gidneyAddNoCarry`, `qecSpecial41` | the adder's measured cells, in reverse | 306,954 ns | down to 306,679 ns, refused below (`LOOP_BORROW_OVERLAP`) |
| `gidneyAddNoCarry`, `qecSpecial41` (its second loop) | the last measured cell | 189,364 ns | a loop of one trip, nothing to order: validates at every period |
| `powerProductRelease`, `qecSpecial62` | the corrections of a lookup's release | 65,200 ns | down to 64,925 ns, refused below (`LOOP_BORROW_OVERLAP`) |
| `gQftMeasure`, `qecSpecial88` and `qecSpecial89` | the corrections of the QFT measurement | 110,400 ns | each down to 110,125 ns, refused below (`LOOP_BORROW_OVERLAP`) |
| `lookupPP`, `qecSpecial113` | the entries of a lookup's table | symbolic | refused at half the period (`LOOP_BORROW_OVERLAP`) |
| `gLoop3Step`, `qecSpecial93`; `gLoop1`, `qecSpecial69` | the 64 entries of a table read | symbolic | refused at half the period (`LOOP_BORROW_OVERLAP`) |
| `gLoop2`, `qecSpecial71`; `gUnloop2`, `qecSpecial72` | the 11 steps of loop 2 and of unloop 2, one after another | at least 43.6 ms and 39.8 ms | refused at half the period (`QUBIT_BUSY`) |
| `lookupPP`, `prepMaskedP`, `gLoop3Step`: `rv_s23`; `gLoop1`: `rv_s61` | the 25 slots of a cat-state check, one after another | 3.6 to 5.1 µs | validates at half the period, refused at a quarter (`LOOP_BORROW_OVERLAP`); in `lookupPP` validated at 1,500 ns and refused at 900 ns |
| the same four units: `rv_layer30`, `rv_layer68` | the layers of a cat state's fan-out | 165 to 181 ns | refused at half the period (`QUBIT_BUSY`) |
| `gLoop1`, `z_sz2` and `z_sz4`; `tailAfterPrimes`, `z_sz6` and `z_sz8` | the transfers between cold and hot storage, one qubit a trip | 3,059 ns | validates down to 1/64 of the period (47 ns), refused at 1/128 (`LOOP_BORROW_OVERLAP`) |

The VM's rule is on windows: a trip may not start using a cell the trips share before the trip before has
finished with it (`LOOP_BORROW_OVERLAP`), and no operation may use a qubit another holds (`QUBIT_BUSY`). Every
loop the compiler overlaps validates down to 275 ns under the listing's period and no further: the request
and Hadamard with which a cat-state round begins before it touches the shared block. For comparison, a loop
the compiler's check does compare: the ANDs of a power product, placed at 107,725 ns, validate at 100,000 ns
and are refused at 80,000 ns for qubits (1,068,655 on 1,054,000) and at 60,000 ns for the shared block.

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1054k.machine` | the point before's machine with 1,054,000 qubits and the corrected factory workspaces | `1412e8d0f23192ad20770bb32aaed25b` |
| `Gidney2025.qec/` | the cold `.qec`, its carried preconditions under the lowered names | `a6fb7ae504c095dbbba02611358b5c72` |
| `Gidney2025.sysprog/` | the listing as compiled | `6f59542cc8369d95b3f739b709e27935` |
| `vm_local_q1054k_3b077728_memory_tails.json` | the VM's verdict in the mode: `RESOURCE_VALIDATED` | |

`gadgets.sysspec` is `../Counterfactual_q1051k_ws/`'s; the instance is `../Instance/rsa2048.inputs` (md5
`93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the VM's `--inputs` alike. Read stage
folders only through `python scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws`,
`P=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_merge_phase` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows`. Use LF-exact inputs.

1. **The cold `.qec`** (about 2.5 min, 0.7 GB): step 1 of `Counterfactual_q1048k_merge_phase` with one more
   option, `--opt placed-requires`, or `join $F/Gidney2025.qec cold.qec`. `prepare_qec` prints
   `reset-read: 4 applications` with each proved, and refuses the output otherwise.

2. **The listing** (about 4 min, 2 GB), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository (it calls `.lake/build/bin/nexpr_canon.exe`). The option list in full, 31 options; the last two
   are this point's:

       qec_sys_staged cold.qec --machine $F/local_q1054k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,stream-decodes,prompt-releases,frame-order,heavy-route,cell-decode,memory-tails,late-prep,wide-loops,guard-windows

   The result is byte for byte the listing of this folder (md5 above).

3. **The VM verdict** (about 6.5 min, 6 GB with `o=60`):

       OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
         FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 resource_vm.exe g25.sysprog --json --validate-resources \
         --memory-tails --inputs $N
