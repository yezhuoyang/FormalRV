# Gidney2025 on 1,054,000 qubits (current point)

The cold-storage program compiled for a machine of 1,054,000 qubits and judged by the VM in its mode
`--memory-tails`. The listing of record is at the audit root,
[`../../../Gidney2025.sysprog/`](../../../README.md); this folder holds its machine, its cold `.qec` and its
verdict.

**Result (VM built at `c814a79d`, mode `--memory-tails`).** On 1,054,000 qubits (`local_q1054k.machine`) the
listing is **validated: 574,585,943,241,604 ns = 6.65 d, 1,053,667 peak qubits**, all six factories in use at
the peak, 1,300 decoders. No record is rewritten before it is read (`record_rewritten_before_read`: 0, no pair
left uncompared). The machine is 5.4% over the paper's one million qubits.

One prime is 26.48 s, 14 times the paper model's 1.832 s. By kind: lookups 10.14 s, additions 8.09 s,
measured fix-ups reserved as taken 3.91 s, X readouts 1.86 s, phaseups 1.48 s, transfers between cold and hot
storage 0.61 s.

Each operation below was cut from the listing with everything it reaches and judged alone by the same VM in
the mode. The whole program's verdict is the one above.

| Operation, alone | Runtime | Peak qubits | Factories at the peak |
|---|---:|---:|---:|
| a 6-bit power product (`powerProduct`) | 7,982,294 ns | 1,053,667 | 3 |
| a 6-bit lookup of 22 bits (`lookupPP`) | 34,449,668 ns | 1,053,667 | 3 |
| a 5-bit lookup of 34 bits | 18,637,552 ns | 1,053,667 | 3 |
| a step of loop 3 | 63,292,973 ns | 1,053,667 | 6 |
| a step of loop 4 | 125,821,522 ns | 1,053,667 | 6 |
| a step of unloop 3 | 140,058,508 ns | 1,053,667 | 6 |
| a step of loop 2 (31 bits) | 39,399,581 ns | 1,034,475 | 4 |
| a step of unloop 2 (21 bits) | 27,168,357 ns | 1,034,475 | 4 |
| a 33-bit addition (`gidneyAddNoCarry`) | 20,280,234 ns | 1,034,475 | 4 |
| the X readout of 32 bits (`mxDescending`) | 6,297,885 ns | 1,019,393 | 6 |

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,300 | 1,550 |
| Classical data, bits/µs | 917,352 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 344,281 | 461,136 |
| Ancilla supply, qubits/µs | 1,402,040 | 1,844,544 |
| Factories | 6 | 6 |

## What the figures rest on

- **The VM's mode.** `--memory-tails`: a loop trip in flight is charged what it still holds
  (`docs/design/VM_PEAK_STAIRCASE.md` §9). The VM's default rule refuses this listing.
- **Resource states are requests to factories** (owner decision 2026-10-14). A |Y+> state is a system call
  served by a factory contract, not a circuit the compiler builds; the machine declares no `factory_y`, so
  `spec factory` serves it (625 output qubits, 23 µs). A 32-bit X readout, for one, holds all six factories
  at its peak.
- **The factory contracts' workspace** is the factory's tiles without the tiles its output lands on: 12,168
  qubits for `factory_ccz` and `factory_autoccz` (owner decision 2026-10-13, a reading of the paper's 3 × 4
  area as holding the factory's output until the state leaves it, l.1171, l.1186, l.1580). The contracts'
  `gates`, `decoders` and `classical_data_bandwidth` are those of every tile. The six tiles of the AutoCCZ
  routing pairs are ours (owner decision 2026-10-09).
- **The machine.** `local_q1054k.machine`: 1,054,000 qubits, sized by the peak the VM measures; the compiler
  counts the ancillas a unit requests and not the maintenance of a held patch.
- **Cold `.qec`.** `Gidney2025.qec/` here (joined LF md5 `a6fb7ae5`): `prepare_qec` with the recipe of
  [`../Counterfactual_q1048k_merge_phase/`](../Counterfactual_q1048k_merge_phase/README.md) and
  `--opt placed-requires`. `prepare_qec` proves each of the four `reset-read` applications and refuses the
  output otherwise.
- **The compiler's checks on the listing** (compiler `c814a79d`; admission control is part of it): C2 35,928
  helper checks and 151 merges match the declared codes, nothing unverified; C5 37,589 separations, 0 not
  proved; C6 2,096 scheduled segments within every machine service; C6 spans 342,403 ends, 0 not proved; C6
  trips 710,427 pairs examined, 0 not proved, 41 loops not compared, of which 23 have trips not proved to run
  one after another and are left to the VM; L3 1,340 decode bands tiled exactly by writes, 4,624 decodes proved
  to start after their writes, 0 open.
- **Proof.** The staged options `wide-loops` and `guard-windows` have no Lean statement; the order of the trips
  they overlap is checked on the listing by C6 trips, or by the VM for the 23 loops above. A negative control
  on each of those loops (its period shortened by hand in a cut) is refused by the VM once the period is short
  enough; one of the 23 is a loop of one trip.

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1054k.machine` | the machine: 1,054,000 qubits, the corrected factory workspaces | `1412e8d0f23192ad20770bb32aaed25b` |
| `Gidney2025.qec/` | the cold `.qec` | `a6fb7ae504c095dbbba02611358b5c72` |
| `../../../Gidney2025.sysprog/` (the audit root) | the listing as compiled | `fe52f317ef5e38e8f81b59ffe7b97edd` |
| `vm_local_q1054k_c814a79d_memory_tails.json` | the VM's verdict in the mode: `RESOURCE_VALIDATED` | |

`gadgets.sysspec` is `../Counterfactual_q1051k_ws/`'s (md5 `cb8b7d5d`); the instance is
`../Instance/rsa2048.inputs` (md5 `93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the VM's
`--inputs` alike. Read stage folders only through `python scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1054k_guard_windows`. Use LF-exact inputs.

1. **The cold `.qec`** (about 2.5 min, 0.7 GB): step 1 of `Counterfactual_q1048k_merge_phase` with one more
   option, `--opt placed-requires`, or `join $F/Gidney2025.qec cold.qec`.

2. **The listing** (about 4 min, 2 GB), with the staged compiler run inside the repository (it calls
   `.lake/build/bin/nexpr_canon.exe`) under `FORMALRV_HEAP_BUDGET_MB=1600`, the 31 options:

       qec_sys_staged cold.qec --machine $F/local_q1054k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,derive-decoders,reserve-maintenance,local-rounds,peel-first,program-room,stream-decodes,prompt-releases,frame-order,heavy-route,cell-decode,memory-tails,late-prep,wide-loops,guard-windows

   The result is byte for byte the listing at the audit root (md5 above).

3. **The VM verdict** (about 5 min, 6 GB with `o=60`):

       OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
         FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 resource_vm.exe g25.sysprog --json --validate-resources \
         --memory-tails --provenance --machine $F/local_q1054k.machine --inputs $N
