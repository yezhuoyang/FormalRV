# Atomic decoder input service

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These examples use the existing decoder syscall with an explicit input phase:

```text
@2000 ns c[7:9] -> decode_syndrome rounds=27 input_ns=1500 ns
```

The job transfers the complete named input for 1,500 ns, then computes for the machine's
700-ns decoder latency. It uses one decoder slot until 4,200 ns. Its input rate is
`ceil(3 * 1000 / 1500) = 2 bits/us`. Compute time is not included in the denominator.
The current conservative model reserves that rate for the entire job, including compute.
The result becomes decoded only at the end. No input is split into independent decode jobs.

The old syntax without `input_ns` keeps its previous fixed-duration meaning. R2 uses that form
for literal inputs that fit; oversized or symbolic authored inputs get the explicit phase.
Compiler-owned complete-round maintenance batching is unchanged. No machine fields were added.

| Example | Classical capacity | Decoder latency | Declared runtime lower | Admitted upper |
| --- | ---: | ---: | ---: | ---: |
| `fast_scheduled` | 2 bits/us | 700 ns | 3,700 ns | 4,200 ns |
| `slow_scheduled` | 1 bit/us | 1,300 ns | 7,300 ns | 7,300 ns |
| `parallel` | 2 bits/us | 700 ns | 6,700 ns | 6,700 ns |

The first two programs use three physical data qubits. The parallel program uses six and
runs two disjoint-input decoder jobs together, each with a 3,000-ns input interval and a
1-bit/us reservation. Both decoder slots and both bits/us are needed. All files contain the
complete machine and program specifications with explicit units.

`compiler/test/sized_decode.ml` lowers actual QEC decode nodes, preserves symbolic payload
size, source round count and record identities, and invokes the resource scheduler. Parallel
measurements improve the fast case from 5,200 to 4,200 ns. These finite upper bounds are proved
against the emitted instruction lists in `Resource.lean`; the runtime lower bounds quantify
over independently admitted reorderings/retimings of those instructions. The lower bound comes
from total reserved classical work, in `(bits/us) * ns`, divided by capacity in `bits/us`:
7,400/2, 7,300/1 and 13,400/2 ns.
The slow and parallel schedules attain this bound for their fixed instruction reservations;
the fast case retains a 500-ns gap. The parallel file has authored per-job bandwidth reservations
rather than a claim that the compiler searches all possible bandwidth allocations.

`QParamSpecSys/SizedDecode.every_duration_lower` proves the stronger local size/latency bound
even when the positive input interval varies. Its `certificate_lower` theorem extracts the
bandwidth premise from the full machine certificate. The existing global bandwidth-volume
theorems continue to hold. Parameter substitution, record readiness, record-identity preservation
and decoder-response links include the new form.

`ftq_vm/test_sized_decode.py` independently checks hand calculations, overlapping service
reservations, parameter scope, explicit units, zero input time, early use of decoded results,
and a one-nanosecond transfer shortfall that would be hidden by averaging over compute time.
Its enormous symbolic input check parses the source without expanding the payload.

After building the proof modules, run
`python -X utf8 FormalRV/Examples/SizedDecode/audit.py` from the repository root. The audit
regenerates all five small listings and the real readout, runs the independent VM checks,
reimports the clean Lean declarations, and records source/artifact hashes in `AUDIT.json`.
Each full small certificate also proves that its admitted schedule inhabits the lower-bound
candidate class. Compiler output alone is never counted as proof of admission.

The 2026-09-15 audit passes 206 clean proof checks (initial build and independent import),
four Lean parser runtime checks, 32 VM tests and byte-identical regeneration of all five small
listings. It also regenerates the actual paper readout and admits a nonempty decoder control.
`ServiceWork.decoders` includes the input intervals in total decoder occupancy; its previous
count-times-latency expression remains available as `decoders_lower`. Existing fixed-duration
examples retain their original resource conclusions.

The real GE2021 `readout.sysprog` now compiles with a 102,375-ns transfer and 12,000-ns compute
phase for its atomic 19,656-bit input. Its machine remains fixed. Bounded routing and shared
maintenance now pass the full readout VM audit in `../RoutingLadder`, at 2,871 qubits and
107,127,345 ns physical completion (116,787,945 ns including call reservations). The full
readout Lean certificate remains open, as do all three complete paper resource certificates.

## Check this example

The local [Resource.lean](Resource.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.SizedDecode.Resource
python -m unittest ftq_vm.test_sized_decode
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
