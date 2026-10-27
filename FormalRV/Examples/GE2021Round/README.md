# GE2021 distance-27 extraction resource certificate

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

This component uses the exact code from `Audit/Resource/PaperInputs/GE2021/program.qec` and
the unchanged component machine. `compiler/tools/ge2021_round.ml` emits its inputs; the
production `qec_sys` compiler emits `round.sysprog`. Both active extraction and idle
maintenance in the real GE2021 readout use this `surfaceRound` implementation.

| Bound | Physical qubits | Time (ns) |
| --- | ---: | ---: |
| Written lower bound | 729 | 351,000 |
| Written upper bound | 1,457 | 400,000 |

## Local proof and caller interface

`VerifiedResourceReindex.reindex` connects the physical certificate to its equal scheduled
source while keeping the ledger and operations as direct fields. This removes a large
conversion bottleneck in later budget/observation checks. The ordinary scheduled-certificate
command uses the same constructor.

The extraction contract reserves 12 gate slots, 12 bits/us classical traffic, 12 qubits/us
routing and 18 qubits/us ancilla preparation. It uses no factory or decoder internally.
The enclosing decoder consumes one decoder slot and raises classical demand to 61 bits/us.
The machine remains at 96 gate slots, 12 decoders, and bandwidths 192/12/20 respectively.

The local interface borrows 729 data qubits and reserves 629 additional private qubits for
the whole 353,800-ns call. All 728 private ancilla identities are released; no private qubits
are returned.

The bounds and explicit machine/gadget specifications appear in `repetition.sysprog`, whose default witness is 27.
The fixture preserves the compiled extraction gadgets and adds a parametric caller; it
is not the output of a new QEC lowering.

Linking and
composing the complete readout's other blocks, maintenance and logical measurement remain
necessary. Full readout and whole-paper resource theorems remain open.

## Reproducible gate

Run from the repository root:

```text
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Round/round.sysprog --json --validate-resources
dune exec --root ftq_vm/ocaml ./resource_vm.exe -- FormalRV/Examples/GE2021Round/repetition.sysprog --json --validate-resources
```

The verdicts of the resource VM in this section are the cases of
`ftq_vm/ocaml/test/cases/ge2021_round_controls.cases`.

The resource VM validates `round.sysprog` at 1,358 qubits and 365,800 ns. It refuses a
machine one unit short of the program's demand on any axis: 1,357 qubits, 11 gates, no decoder,
60 bits/us classical, 11 qubits/us routing or 17 qubits/us ancilla preparation
(`CAPACITY_NOT_ADMITTED`), and validates on the machine that has exactly that demand on all
six. With the machine's decoder latency changed from 12,000 ns to 6,000
or 24,000 ns it validates the unchanged circuit at 359,800 or 377,800 ns. With the ancilla and
record addresses moved to 1,000,000 and 700,000 and the entry delayed by 42 ns it validates
the same 1,358 qubits; large virtual addresses add no physical qubits. With 100 more
resident data qubits the reserved peak is 1,458, one above the program's written budget of
1,457, and the VM refuses the listing (`PROGRAM_BUDGET`); with that budget raised by 100 it
validates at 1,458 qubits.

On `repetition.sysprog` at one round the resource VM refuses a one-nanosecond-short
transfer, 191 bits/us in place of the required 192 and a missing decoder slot
(`CAPACITY_NOT_ADMITTED`); it also refuses a zero-round instance (`DURATION`). On a
96 bits/us machine it refuses the unchanged transfer (`CAPACITY_NOT_ADMITTED`) and, with the
input interval recomputed, the unchanged runtime budget (`PROGRAM_BUDGET`); with the interval
and the budget both recomputed at 96 bits/us it admits one round at 373,384 ns and the same
1,358 qubits.
At two rounds it refuses a retired ancilla identity reused by the next call
(`LOOP_PRIVATE_ALIAS`). It validates the listing whose second call writes the first call's
syndrome record, and counts the 728 bits in the report-only findings `record_overwrite` and
`read_unwritten` of `protocol_findings`. It refuses one nanosecond of overlap between the two
calls on three sums in turn: 24 qubits/us of routing against the machine's 12, then
36 qubits/us of ancilla preparation against the machine's 20 (`CAPACITY_NOT_ADMITTED`), then
1,987 qubits against the program's written budget of 1,358 (`PROGRAM_BUDGET`). With those
three widened it validates the overlap on the borrowed data qubits at 1,987 qubits and counts
nothing. Both rules are among those listed
in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. The resource VM refuses an ancilla
register shortened by one address, a syndrome register shortened by one bit
(`REGISTER_BOUNDS`), and a gadget return span shortened by one nanosecond (`CALL_SPAN`).

The repeated listing retains the source loop and batch-decodes its outputs. The resource VM
validates it at these round counts:

| Rounds | Decoder input bits | Input transfer (ns) | Physical completion (ns) | Peak qubits |
| --- | ---: | ---: | ---: | ---: |
| 1 | 728 | 3,792 | 369,592 | 1,358 |
| 2 | 1,456 | 7,584 | 727,184 | 1,358 |
| 27 | 19,656 | 102,375 | 9,666,975 | 1,358 |

These witnesses explicitly reserve input transfer at 192 bits/us followed by 12,000 ns
decoding. The original single-round certificate uses the existing fixed-duration decoder
whose entire 728-bit traffic fits its 12,000-ns interval; the repeated listing uses
the separate sized-decoder instruction.

Complete paper resource theorems remain **0/3**; the next integration target is the
preserved-loop GE2021 readout.

## Check this example

No Lean module checks the files of this folder.

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
