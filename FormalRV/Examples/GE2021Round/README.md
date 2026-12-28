# GE2021Round: one extraction round of the distance-27 code

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

One syndrome extraction of the distance-27 surface code of the GE2021 audit: 729 data qubits, 728 checks, then one
decoder call. The gadget `surfaceRound` compiled here is, byte for byte, the one in
[`GE2021Readout`](../GE2021Readout/README.md), where both the active extraction and the idle maintenance call it.

| File | What it is |
|---|---|
| `round.qec` | The code of `FormalRV/Audit/Resource/PaperInputs/GE2021/program.qec`, one `extract` and one `decode` |
| `round.machine` | The component machine; its latencies and rates are test assumptions, not values of the paper |
| `round.sysspec` | The budgets of the two gadgets and of the program |
| `round.sysprog` | The compiled listing (`compiler/bin/qec_sys.ml`) |
| `repetition.sysprog` | The same gadgets under a written caller that repeats the round `n` times (witness `n=27`) |

`compiler/tools/ge2021_round.ml` writes the first three files from the audit's `.qec` stage and a machine file.

## One round

```
@0 ns       call surfaceRound(0, 0, 0)
@353800 ns  syndrome[0:727] -> decode_syndrome  rounds=1
```

The call borrows the 729 data qubits and reserves 629 private qubits for its whole span of 353,800 ns, so the peak is
729 + 629 = 1,358 physical qubits. All 728 private ancilla names are released before the call ends. The decoder takes
12,000 ns, which gives 353,800 + 12,000 = 365,800 ns.

| Bound of the program | Physical qubits | Time (ns) |
|---|---:|---:|
| Written lower bound | 729 | 351,000 |
| Written upper bound | 1,457 | 400,000 |
| Resource VM | 1,358 | 365,800 |

| Service | `surfaceRound` | Whole round | Machine |
|---|---:|---:|---:|
| Gate slots | 12 | 12 | 96 |
| Decoders | 0 | 1 | 12 |
| Classical traffic (bits/us) | 12 | 61 | 192 |
| Routing (qubits/us) | 12 | 12 | 12 |
| Ancilla preparation (qubits/us) | 18 | 18 | 20 |

The 61 bits/us are the 728 syndrome bits read within the 12,000 ns of the decoder, rounded up.

## Repeated rounds

`repetition.sysprog` keeps the source loop and decodes all rounds in one batch:

```
for 0 <= i < n every 353800 ns:
  @0 ns  call surfaceRound(0, 728*i, 728*i)
@353800*n ns  syndrome[0:728*n - 1] -> decode_syndrome  rounds=n  input_ns=(728000*n + 191)/192 ns
```

Here the decoder input has an interval of its own, `input_ns`: 728·n bits at 192 bits/us, before 12,000 ns of decoding.
The time is 353,800·n plus the transfer plus 12,000 ns; the peak does not grow with `n`.

| Rounds | Decoder input bits | Input transfer (ns) | Completion (ns) | Peak qubits |
|---:|---:|---:|---:|---:|
| 1 | 728 | 3,792 | 369,592 | 1,358 |
| 2 | 1,456 | 7,584 | 727,184 | 1,358 |
| 27 | 19,656 | 102,375 | 9,666,975 | 1,358 |

## Check this example

From the repository root:

```sh
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Round/round.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Round/repetition.sysprog --json --validate-resources
```

Both print `RESOURCE_VALIDATED` with the numbers above. `dune runtest --root ftq_vm/ocaml` runs these and the changed
listings of `ftq_vm/ocaml/test/cases/ge2021_round_controls.cases`:

| Change | Verdict |
|---|---|
| `round`, machine with exactly 1,358 qubits, 12 gates, 1 decoder and 61/12/18 bandwidths | validated |
| `round`, machine one unit below that on any one axis | `CAPACITY_NOT_ADMITTED` |
| `round`, decoder latency 6,000 or 24,000 ns | validated at 359,800 or 377,800 ns |
| `round`, ancillas from address 1,000,000, records from 700,000, start 42 ns later | validated, 1,358 qubits |
| `round`, 100 more resident data qubits: peak 1,458 against the budget of 1,457 | `PROGRAM_BUDGET`; validated with the budget raised by 100 |
| `repetition`, zero rounds | `DURATION` |
| `repetition`, one round, transfer 1 ns too short, 191 bits/us, or no decoder | `CAPACITY_NOT_ADMITTED` |
| `repetition`, one round at 96 bits/us | `CAPACITY_NOT_ADMITTED`; with `input_ns` recomputed `PROGRAM_BUDGET`; with the budget recomputed too, validated at 373,384 ns |
| `repetition`, two rounds that use the same ancilla names | `LOOP_PRIVATE_ALIAS` |
| `repetition`, two rounds that write the same records | validated; 728 bits counted under `record_overwrite` and `read_unwritten` |
| `repetition`, two rounds overlapping by 1 ns | `CAPACITY_NOT_ADMITTED` (routing 24, preparation 36); on a wider machine `PROGRAM_BUDGET` at 1,987 qubits; validated with that budget |
| `repetition`, ancilla or syndrome register one short | `REGISTER_BOUNDS` |
| `repetition`, gadget span 1 ns short | `CALL_SPAN` |

No Lean module checks the files of this folder. A bound on this component is not a bound on the GE2021 program.
