# Adder cells that overlap: 1,050,000 qubits

No longer the current point: [`../Counterfactual_q1054k_guard_windows/`](../Counterfactual_q1054k_guard_windows/README.md) is this cold `.qec` on 1,054,000 qubits, compiled
with the staged options `wide-loops` and `guard-windows` in addition and against the factory contracts as corrected on
2026-10-13 (6.19 d, 1,053,667 peak qubits).

This is [`../Counterfactual_q1048k_cell_decode/`](../Counterfactual_q1048k_cell_decode/README.md) compiled with
two more options of the staged compiler, `memory-tails` and `late-prep`, for a machine of 1,050,000 qubits, and
judged by the VM in its mode `--memory-tails` (owner decisions 2026-10-12: a VM rule for loop trips that
overlap, within the VM's design and for every program; the machine of 1,050,000 qubits; installed the same day: this point
was the current one until 2026-10-13). The program and its cold `.qec` are the same.
- **What was charged in excess.** An adder cell (`gidneyInterior`, 438,760 ns) holds its factory's workspace,
  24,336 qubits, for its first 150 µs only. A second cell in flight was still charged a second whole peak
  (39,323 qubits), which the machine does not hold. So the cells ran one after another, each waiting 150 µs
  for its own magic state after the cell before it had ended. The paper's six factories run continuously
  (l.1192).
- **What changed.**
  - **The VM's mode** (VM `a57db395`; `docs/design/VM_PEAK_STAIRCASE.md` §9). A loop trip in flight is charged what
    its body still holds at its age, and a call laid at an exact time its decreasing curve, where the default
    rule charges a whole peak per trip in flight and a call its peak until it returns. The mode is asked for
    with `--memory-tails`; the verdict then says `memory_tails: true`. Nothing in it names this program.
  - **`memory-tails`** (compiler `77a38c67`;
    [finding F75](../../../../../../docs/design/QEC_TO_SYS_PASSES.md)): the scheduler bounds the trips in flight
    by the same curve. The cells now start every 288,510 ns, a cell without its wait for a state.
  - **`late-prep`** (finding F76): a fresh logical ancilla is prepared just before its first use. Each cell
    requested the two |+> ancillas of its carry's CNOTs at its start and held them, maintained, for 297 and
    399 µs; it now requests them at 178 and 279 µs and holds them 119 and 120 µs. No operation is later for it.
- **What it gives.** A prime is 29.03 s where it was 31.19 s; a 33-bit addition 20.5 ms where it was 25.0 ms.
  The peak is 1,096 qubits lower than the point before's, on a machine 2,000 qubits larger.

**Result (VM at `a57db395`, mode `--memory-tails`).** On 1,050,000 qubits (`local_q1050k.machine`) the listing as
compiled is **validated: 629,850,887,585,355 ns = 7.29 d, 1,046,643 peak qubits**, two factories at a time, 1,298
decoders at the peak. That is 6.9% less time than the point before; the machine is 5.0% over the paper's one
million qubits.

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| cold merges on the inner check phase ([`../Counterfactual_q1048k_merge_phase/`](../Counterfactual_q1048k_merge_phase/README.md)) | 8.19 d | 32.62 s | 1,047,739 | 1,048,000 |
| a yoked block decoded patch by patch ([`../Counterfactual_q1048k_cell_decode/`](../Counterfactual_q1048k_cell_decode/README.md)) | 7.83 d | 31.19 s | 1,047,739 | 1,048,000 |
| this point (adder cells that overlap, under the VM's mode) | **7.29 d** | 29.03 s | **1,046,643** | 1,050,000 |

Each operation below was cut from the listing with everything it reaches and judged alone by the VM, the
point before's by the VM's default rule and this point's in the mode. The whole program's verdict is the one
above.

| Operation, alone | The point before | This point |
|---|---:|---:|
| a 33-bit addition (`gidneyAddNoCarry`) | 25,033,366 ns | 20,525,866 ns |
| a 34-bit comparison (`gidneyCompare`) | 25,199,701 ns | 20,541,951 ns |
| a step of loop 2 (31 bits) | 48,430,429 ns | 39,864,679 ns |
| a step of unloop 2 (21 bits) | 33,041,165 ns | 27,480,915 ns |
| a step of loop 3 | 75,348,592 ns | 69,297,002 ns |
| a step of loop 4 | 142,565,482 ns | 127,571,542 ns |
| a step of unloop 3 | 168,578,646 ns | 159,331,266 ns |
| a 6-bit lookup (`lookupPP`) | 45,215,608 ns | 45,182,008 ns |
| a 6-bit power product (`powerProduct`) | 14,186,944 ns | 14,186,944 ns |
| the X readout of 32 bits (`mxDescending`) | 1,625,035 ns | 1,171,195 ns |

One prime is 16 times the paper model's 1.832 s. The lookups are as they were: their ANDs still wait 150 µs
each for a state of their own.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,298 | 1,550 |
| Classical data, bits/µs | 870,274 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 328,833 | 461,136 |
| Ancilla supply, qubits/µs | 1,387,196 | 1,844,544 |
| Factories | 2 | 6 |

## Status of the figures

- **The verdict is taken in a mode.** The VM's default rule refuses this listing: it charges the two cells in
  flight two whole peaks (1,078,003 qubits in the 33-bit addition alone). The mode's rule and the argument that
  its charge is an upper bound are in `docs/design/VM_PEAK_STAIRCASE.md` §9; its cases
  (`ftq_vm/ocaml/test/cases/tail_of_a_trip.cases`) set every loop beside its trips written out, and a
  generator test (`ftq_vm/ocaml/test/tail_loops.ml`) does so for random bodies. The mode is refused together
  with `--require-specs`.
- **The machine.** `local_q1050k.machine` is the point before's with `qubits: 1050000`. The VM's peak is
  1,046,643: the scheduler counts the ancillas a unit requests and not the maintenance of a held patch, so the
  machine it is given and the peak the VM measures differ. Compiled for 1,048,000 qubits the same options give a
  prime of 29.46 s (listing md5 `e4ff3f66`); the operations above validate alone on it, at the same peak, and
  the whole program was not run.
- **Cold `.qec`.** `../Counterfactual_q1048k_merge_phase/Gidney2025.qec/` (joined LF md5 `8e295c70`), unchanged.
- **Proof.** Neither option has a Lean statement, and the VM's mode has none. `late-prep` moves three
  statements of a preparation later and keeps every order the scheduler keeps; `memory-tails` changes the
  period of loops whose trips the compiler's order check proves (1,367,985 trip pairs in order, 0 not proved).
- **Compile.** The staged compiler at `77a38c67`, at the instance `../Instance/rsa2048.inputs`, with the
  point before's option list and `memory-tails,late-prep`, in one pass (about 4.5 min, 2 GB under
  `FORMALRV_HEAP_BUDGET_MB=1600`). The staged checkers: C2 0 unverified (35,928 helper checks, 151 merges); C5
  37,458 separations, 0 not proved; C6 2,138 scheduled segments within every machine service, 1,367,985 trip
  pairs examined, 29 loops not compared, 129 left to the VM as before, 0 not proved; L3 1,381 decode
  bands tiled exactly by writes, 0 not tiled, 4,665 decodes proved to start after their writes, 0 open.
- **VM.** The VM at `a57db395` (the commit of its source; `ftq_vm/ocaml/resource_vm.ml` md5 `aad745af`), run with
  `--memory-tails` and `OCAMLRUNPARAM=s=8M,o=60` (about 6 GB, 6.5 min; the verdict does not depend on it).
  The same listing on the VM of the branch before its landing gave the same verdict. The round-block check's verdict, carried conjuncts and streamed decodes: as at
  [`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1050k.machine` | the point before's machine with 1,050,000 qubits | `5ee32404ec9f081b6323567c5f54a6f6` |
| `Gidney2025.sysprog/` | the listing as compiled | `bc72f8e7626fc20523e0cc12ad6ed46a` |
| `vm_local_q1050k_a57db395_memory_tails.json` | the VM's verdict in the mode: `RESOURCE_VALIDATED` | |

The cold `.qec` is `../Counterfactual_q1048k_merge_phase/Gidney2025.qec/`; `gadgets.sysspec` is
`../Counterfactual_q1051k_ws/`'s; the instance is `../Instance/rsa2048.inputs` (md5
`93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the VM's `--inputs` alike. Read stage
folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws`,
`P=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_merge_phase` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1050k_memory_tails`. Use LF-exact inputs.

1. **The cold `.qec`**: step 1 of `Counterfactual_q1048k_merge_phase`, or `join $P/Gidney2025.qec cold.qec`.

2. **The listing** (about 4.5 min, 2 GB), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository; the option list is the point before's with two more:

       qec_sys_staged cold.qec --machine $F/local_q1050k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt <Counterfactual_q1048k_cell_decode's list>,memory-tails,late-prep

3. **The VM verdict** (about 6.5 min, 6 GB with `o=60`):

       OCAMLRUNPARAM=s=8M,o=60 FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 \
         FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 resource_vm.exe g25.sysprog --json --validate-resources \
         --memory-tails --inputs $N

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
