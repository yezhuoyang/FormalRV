# Streamed decodes, decoder latency growing with its input: 1,051,000 qubits

No longer the current point: [`../Counterfactual_q1055k_local/`](../Counterfactual_q1055k_local/README.md)
runs the hot data blocks' rounds without routes (15.35 d on 1,055,000 qubits, peak 1,054,214). This
folder's machine, with `qubits` raised, is that point's.

This is [`../Counterfactual_q1051k_ws/`](../Counterfactual_q1051k_ws/README.md) with a decoder that decodes the
syndrome while its rounds run, and whose latency grows with what it decodes (owner decision 2026-10-10).
- **The machine** declares `decoder_latency_model: 10000 + 1000*n/624 ns` ([machine specification](../../../../../../MachineSpectable.md#decoder-latency-as-a-function-of-the-input)): a
  decoding job of `n` bits takes 10 µs plus its bits at the machine's 624 bits/µs decoder rate.
- **The compile** adds the staged option `stream-decodes` (`docs/design/STREAMED_DECODE.md`): every decode of a
  syndrome band is decoded in jobs of the machine's `decoder_window_rounds` (10) rounds while the rounds run,
  so after its last round it waits for its last job only, about 20 µs for a hot block's 10 rounds. Record and
  readout decodes stay batch decodes.

The previous point charged every decode its whole input after its last round (25 µs for a block's 25 rounds,
plus 10 µs) and the gap study found that model to be 3.92 d of its 19.05 d (section 2.9).

**Result (VM at `bdc535d0`, 2026-10-10).** On 1,051,000 qubits (`stream_q1051k.machine`, every other field the
paper's) the listing as compiled is **validated: 1,391,551,526,185,451 ns = 16.11 d, 1,050,388 peak qubits**,
one factory at a time, 1,107 decoders at the peak. The peak is the previous point's: streaming changes when a
decode ends, not which blocks are live.

| Service | VM reservation | Machine limit |
|---|---:|---:|
| Decoders | 1,107 | 1,550 |
| Classical data, bits/µs | 809,454 | 922,272 |
| Qubit routing, qubits/µs | 121,680 | 121,680 |
| Parallel gates | 314,325 | 461,136 |
| Ancilla supply, qubits/µs | 1,327,100 | 1,844,544 |
| Factories | 1 | 6 |

| Decoder latency (with `stream-decodes` unless stated) | Runtime | One prime |
|---|---:|---:|
| the previous point: constant 10 µs, whole input after the last round, batch | 19.05 d | 76.05 s |
| this point: 10 µs + n/624 µs per job of 10 rounds | **16.11 d** | 64.30 s |
| 10 µs whatever the job (the paper's reaction time) | 15.01 d | 59.93 s |

More decoders are busy at once (1,107 against 632): a streamed decode holds `⌈F/arrival⌉` decoders while its
rounds run, so that each job finishes before the next one arrives. Lookups are still the largest kind, 28.4 s of
the 64.3 s prime ([gap study §2.10](../../Reports/GAP_ATTRIBUTION.md#210-the-current-points-prime-measured-2026-10-10)).

## Status of the figures

- **Compile.** The staged compiler at `b8f0bd1c`, with `peel-first`, `program-room`, `keep-routes` and
  `stream-decodes`. Every staged checker passed: C2 0 unverified (36,023 helper checks, 206 merges); C5 38,013
  separations, 0 not proved; C6 1,155,105 trip pairs examined, 29 loops not compared, 92 left to the
  VM, 0 not proved.
- **VM.** The resource VM at `bdc535d0` (it reads `decoder_latency_model`; the VM `9dabe3ba` refuses the
  field), in measured-services mode, table arguments abstracted.
- **What the window assumes.** A streamed decode's window is its rounds times the shortest round-helper span.
  That is a lower bound on the rounds' time while no rounds loop runs faster than its helper; all 490 rounds
  loops of this listing are at least as slow. The VM checks only that the window lies inside the decode's
  frame.
- **Proof.** As at `Counterfactual_q1051k_ws`: the `.prog` stage is proved; the `.qppm` → `.qec` chain still
  lacks its `when !` / `|AutoCCZ>` rules (in progress).

## Files

| File | What it is | md5 (LF) |
|---|---|---|
| `stream_q1051k.machine` | `../Counterfactual_q1051k_ws/paper_q1051k.machine` with `decoder_latency_model: 10000 + 1000*n/624 ns` | `c596423d6625933191bdb598c660d3a1` |
| `Gidney2025.sysprog/` | the listing as compiled | `ac2198b98699a540e5271f7e7f388ce8` |
| `vm_stream_q1051k_bdc535d0.json` | the VM's verdict: `RESOURCE_VALIDATED` | |

The cold `.qec` is `../Counterfactual_q1051k_ws/Gidney2025.qec/` (`2d9b659a`, unchanged), and `gadgets.sysspec`
is `Counterfactual_q1051k_ws`'s; `spec.args` and `execution.inputs` are `../PaperMachine_q1M/`'s. Read stage
folders only through `python3 scripts/program_sources.py join DIR OUT`.

## Reproducing

From the repository root, with `Q=FormalRV/Audit/Gidney2025/Resource/Inputs/PaperMachine_q1M`,
`W=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_ws` and
`F=FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q1051k_stream`. Use LF-exact inputs.

1. **The listing** (about 3 min), with the 4 GiB-stack copy of the staged compiler, run inside the repository:

       qec_sys_staged <(join $W/Gidney2025.qec) --machine $F/stream_q1051k.machine --system-spec $W/gadgets.sysspec \
         --maintenance background --point $Q/execution.inputs -o g25.sysprog --opt <PaperMachine_q1M's list>,stream-decodes

2. **The VM verdict** (about 4.5 min):

       FORMALRV_VM_ACTUAL_SERVICES=1 FORMALRV_VM_STRUCTURE_LIMIT=4000000000 FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 \
         resource_vm.exe g25.sysprog --json --validate-resources --inputs $Q/execution.inputs

**Listing.** The compiled listing `Gidney2025.sysprog/` was removed on 2026-10-26: it is compiled output, regenerable from this folder's inputs with the compiler and options above, and it is in git at `e4d8062db`. The verdict JSON beside it is kept.
