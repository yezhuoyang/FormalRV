# Dead blocks read out: 1,048,000 qubits

No longer the current point: [`../Counterfactual_q1048k_heavy_route/`](../Counterfactual_q1048k_heavy_route/README.md) is this `.qec` on the same machine, compiled
with the staged options `frame-order` and `heavy-route` (8.46 d, the same peak).

This is [`../Counterfactual_q1048k_prompt_releases/`](../Counterfactual_q1048k_prompt_releases/README.md) with
the cold `.qec` lowered with two more options of `prepare_qec`, `gadget-read` and `reset-read` (owner decision
2026-10-12: this point was the current one until the same day). The program, the machine, the staged compiler and its option list
are the same.
- **What was wrong.** Twice the lowering spent a surgery on a block that is dead right after it.
  - A fused CNOT, CZ or fan-out prepares a block `x` for itself, uses it in two surgeries and measures `Z_x`
    last. Without a layout file that measurement is a transversal readout, as the Lean rule has it
    (`LayoutRules.fusedBlock`). With a layout file the lowering fell back to a one-body surgery: 25 cat
    rounds and 25 rounds, 38 to 47 µs, for a block released next.
  - A measured uncomputation is ppmc's `H` on the qubit, `measure Z q -> c` and `when c: [fix-up; frame X q]`.
    It was lowered as written: the `H` as three quarter rotations, each with its own `|Y+>` block (about
    94 µs each), then a one-body surgery for the measurement. The rule that makes it one transversal X
    readout and a reset (`reset-read`) existed only in the older lowering (R1), which cannot lower this
    program, and was off under a layout file.
- **What changed.** `gadget-read` reads `x` out transversally under a layout file too; `reset-read` is in the
  pass chain and reads the qubit's own family's code under a layout (compiler `3309e4a2`,
  [passes document, the optional-pass table and section 8.5](../../../../../../docs/design/QPPM_TO_QEC_PASSES.md)).
  Without the two options the lowering prints what it printed. In this `.qec` 36 one-body surgeries on
  logical-ancilla blocks became readouts, and four gadgets take the reset read: the two measured adder cells
  (`gidneyMeasInteriorRev`, `gidneyMeasFirstRev`), the power product's release and the comparison.
- **What it gives.** A prime is 42.21 s where it was 58.47 s. The peak and every service reservation are the
  same.

**Result (VM at `33982b32`).** On 1,048,000 qubits (`local_q1048k.machine`) the listing as compiled is
**validated: 915,945,758,248,417 ns = 10.60 d, 1,047,739 peak qubits**, one factory at a time, 1,131 decoders
at the peak. That is 27.8% less time than the point before, on the same machine: 4.8% over the paper's one
million qubits.

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| no surface round routed ([`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md)) | 14.69 d | 58.50 s | 1,055,525 | 1,056,000 |
| releases not moved late ([`../Counterfactual_q1048k_prompt_releases/`](../Counterfactual_q1048k_prompt_releases/README.md)) | 14.68 d | 58.47 s | 1,047,739 | 1,048,000 |
| this point (dead blocks read out) | **10.60 d** | 42.21 s | **1,047,739** | 1,048,000 |

| Operation | The point before | This point |
|---|---:|---:|
| a 6-bit lookup (`lookupPP`) | 84.9 ms | 59.1 ms |
| its release (`powerProductRelease`) | 37.0 ms | 15.7 ms |
| a 32-bit addition (`gidneyAddNoCarry`) | 35.9 ms | 24.3 ms |
| the adder's forward cell (`gidneyInterior`), period | 489,619 ns | 438,760 ns |
| the adder's measured cell (`gidneyMeasInteriorRev`), period | 605,492 ns | 306,954 ns |
| one released product, period | 519,629 ns | 214,813 ns |

With `gadget-read` alone a prime is 52,714,126,733 ns (listing `1fa5084f`, not run through the VM). Both
options on 1,088,000 qubits, where the adder's forward cells overlap by the wait for the magic state: a prime
of 40,082,623,168 ns (listing `b50ae537`, not run through the VM).

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,131 | 1,550 |
| Classical data, bits/µs | 863,152 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 315,741 | 461,136 |
| Ancilla supply, qubits/µs | 1,358,228 | 1,844,544 |
| Factories | 1 | 6 |

## Status of the figures

- **Cold `.qec`.** `Gidney2025.qec/` here (joined LF md5 `ae8b49ad`): `prepare_qec` at `3309e4a2` on the
  committed `.qppm`, with the recipe of [`../Counterfactual_q1055k_local/`](../Counterfactual_q1055k_local/README.md)
  and `--opt gadget-read --opt reset-read`. It has 151 surgeries where the point before has 206, and 41
  `|Y+>` preparations where it has 53.
- **Proof.** The lowering is the pass chain's with a layout file, as before (its Lean L4/L5 proof is pending).
  `reset-read` has no Lean pass: `prepare_qec` prints that and writes it into the `.qec`'s notes. Its rule
  and bytes are R1's (the chain agrees with R1 on `FormalRV/Examples`, `compiler/test` and
  `compiler/examples` with the option on). `gadget-read` makes the layout path take the readout the Lean rule
  for the fused gate already has.
- **Compile.** The staged compiler of the point before (its sources are unchanged), at the instance
  `../Instance/rsa2048.inputs`, with the same option list, in one pass. The staged checkers: C2 0 unverified
  (36,023 helper checks, 151 merges); C5 37,553 separations, 0 not proved; C6 1,199,880 trip pairs examined, 29 loops not compared, 178 left to the VM (155 at the point before), 0 not proved; the round-block
  check: 171 data calls inside the hot family's extent and 215 logical-ancilla calls on a block the calling
  gadget holds, 0 not proved.
- **VM, the round-block check's verdict, carried conjuncts, streamed decodes.** As at
  [`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `Gidney2025.qec/` | the cold `.qec` with `gadget-read` and `reset-read` | `ae8b49ad06390857a004b1b0be7ec335` |
| `local_q1048k.machine` | the point before's machine, unchanged | `9332e865a42bb9c26cfc1c67969cf67d` |
| `Gidney2025.sysprog/` | the listing as compiled | `e25a9ac179dfd17d83d92d3653808332` |
| `vm_local_q1048k_33982b32.json` | the VM's verdict: `RESOURCE_VALIDATED` | |

`spec.args` is `../Counterfactual_q1055k_local/`'s; `yoked_ws.qec/`, `gidney2025.layout` and
`gadgets.sysspec` are `../Counterfactual_q1051k_ws/`'s; the instance is `../Instance/rsa2048.inputs` (md5
`93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the VM's `--inputs` alike. Read stage
folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws`,
`L=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_reset_read`. Use LF-exact inputs.

1. **The cold `.qec`** (about 2.5 min, 0.7 GB): step 1 of `Counterfactual_q1055k_local` with two more options.

       prepare_qec <(join FormalRV/Audit/Gidney2025/Gidney2025.qppm) --code surface --distance 25 \
         --layout $W/gidney2025.layout --codes-from <(join $W/yoked_ws.qec) $(cat $L/spec.args) \
         --opt synth-rotations --opt fuse-toffoli --opt fuse-ccz --opt fuse-hcxh --opt fuse-cx-pair \
         --opt fuse-cx --opt fuse-cz --opt dead-port-read --opt stream-z --opt fuse-fanout \
         --opt family-extents --opt gadget-read --opt reset-read --requires -o cold.qec

2. **The listing** (about 3 min, 2.4 GB), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository; the option list is the point before's:

       qec_sys_staged cold.qec --machine $F/local_q1048k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt <PaperMachine_q1M's list up to program-room>,stream-decodes,prompt-releases

3. **The VM verdict** (about 5.5 min, 10 GB):

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $N

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
