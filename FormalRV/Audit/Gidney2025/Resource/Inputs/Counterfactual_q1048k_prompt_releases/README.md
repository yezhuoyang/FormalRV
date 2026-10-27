# Prompt releases: 1,048,000 qubits

No longer the current point: [`../Counterfactual_q1048k_reset_read/`](../Counterfactual_q1048k_reset_read/README.md) is this recipe on the same machine with the cold
`.qec` lowered with `gadget-read` and `reset-read` (10.60 d, the same peak).

This is [`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md) compiled
with the staged option `prompt-releases`, on a machine of 8,000 fewer qubits (owner decision 2026-10-12: this
point was the current one until the same day).
- **What was wrong.** The scheduler's late placement (`late-items`) moves every item that holds no ancillas of
  its own as late as the items after it allow, releases included. A release moved later frees nothing sooner
  and lets nothing start sooner; it keeps its ancillas live, and counted in the unit's peak, for longer. The
  adder cell (`gidneyInterior`) held its factory's workspace (24,336 qubits) to the cell's end, 490 µs, where
  the `|AutoCCZ>` is delivered after 150 µs.
- **What changed.** With `prompt-releases` the late placement leaves a release where the list scheduler put
  it, after the last use of its ancillas (compiler `eb915f5c`,
  [passes document, F69](../../../../../../docs/design/QEC_TO_SYS_PASSES.md)). The program, the cold `.qec`
  and every other compiler pass are the same; without the option every listing is byte for byte what it was.
- **What it gives.** 7,786 fewer qubits are live at the peak, so the machine is lowered from 1,056,000 to
  1,048,000 qubits; every other field is the same. The time does not fall: the adder cells still do not
  overlap (period 489,619 ns), on this machine or on 1,056,000 or 1,064,000 qubits.

**Result (VM at `33982b32`).** On 1,048,000 qubits (`local_q1048k.machine`) the listing as compiled is
**validated: 1,268,697,381,020,629 ns = 14.68 d, 1,047,739 peak qubits**, one factory at a time, 1,131
decoders at the peak. That is 4.8% over the paper's one million qubits (the point before: 5.6%).

| | Runtime | One prime | Peak qubits | Machine |
|---|---:|---:|---:|---:|
| data rounds without routes ([`../Counterfactual_q1055k_local/`](../Counterfactual_q1055k_local/README.md)) | 15.39 d | 61.29 s | 1,054,214 | 1,055,000 |
| no surface round routed ([`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md)) | 14.69 d | 58.50 s | 1,055,525 | 1,056,000 |
| this point (releases not moved late) | **14.68 d** | 58.47 s | **1,047,739** | 1,048,000 |

The run time falls by 0.04% (1,269,245,457,103,649 ns at the point before) and the peak by 0.74%. The same
recipe on the point before's machine, 1,056,000 qubits: listing `ed479112`, validated at
1,268,361,976,047,829 ns with the same peak; on 1,064,000 qubits: `58e352b2`, 1,268,224,813,020,629 ns.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,131 | 1,550 |
| Classical data, bits/µs | 863,152 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 315,741 | 461,136 |
| Ancilla supply, qubits/µs | 1,358,228 | 1,844,544 |
| Factories | 1 | 6 |

## Status of the figures

- **Cold `.qec`.** [`../Counterfactual_q1055k_local/Gidney2025.qec/`](../Counterfactual_q1055k_local/README.md)
  (joined LF md5 `d425578f`), not copied here.
- **Compile.** The staged compiler at `eb915f5c`, at the instance `../Instance/rsa2048.inputs`, with the option
  list of `Counterfactual_q1056k_ancilla_local` plus `prompt-releases`, in one pass. The staged checkers: C2 0
  unverified (36,023 helper checks, 206 merges); C5 38,013 separations, 0 not proved; C6 1,322,145 trip pairs
  examined, 29 loops not compared, 155 left to the VM (92 at the point before), 0 not proved; the
  round-block check: 183 data calls inside the hot family's extent and 294 logical-ancilla calls on a block
  the calling gadget holds, 0 not proved.
- **Guards, VM, the round-block check's verdict, carried conjuncts, streamed decodes, proof.** As at
  [`../Counterfactual_q1056k_ancilla_local/`](../Counterfactual_q1056k_ancilla_local/README.md).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1048k.machine` | `../Counterfactual_q1056k_ancilla_local/local_q1056k.machine` with `qubits` 1,048,000 | `9332e865a42bb9c26cfc1c67969cf67d` |
| `Gidney2025.sysprog/` | the listing as compiled | `c04e13c5f508686ac216e32de602cc29` |
| `vm_local_q1048k_33982b32.json` | the VM's verdict: `RESOURCE_VALIDATED` | |

The cold `.qec` and `spec.args` are `../Counterfactual_q1055k_local/`'s; `yoked_ws.qec/`, `gidney2025.layout`
and `gadgets.sysspec` are `../Counterfactual_q1051k_ws/`'s; the instance is `../Instance/rsa2048.inputs` (md5
`93f5c785d4855f9e91f16c7be37bebf7`), for the compile's `--point` and the VM's `--inputs` alike. Read stage
folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `N=FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws`,
`L=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1055k_local` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1048k_prompt_releases`. Use LF-exact inputs.

1. **The cold `.qec`**: step 1 of `Counterfactual_q1055k_local`, or the join of `$L/Gidney2025.qec`.

2. **The listing** (about 3 min), with the 4 GiB-stack copy of the staged compiler, run inside the
   repository. The option list is `Counterfactual_q1056k_ancilla_local`'s with `prompt-releases` added:

       qec_sys_staged cold.qec --machine $F/local_q1048k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $N -o g25.sysprog \
         --opt <PaperMachine_q1M's list up to program-room>,stream-decodes,prompt-releases

3. **The VM verdict** (about 5 min):

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $N

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
