# Streaming maintenance batches

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These three files are fresh output of `Rules2.maintain_block` followed by the compiler's
ancilla-retirement pass. The fixture uses the existing declared [[4,2,2]] code with +XXXX and
+ZZZZ checks. It exercises compiler-owned maintenance; it is not a complete paper program.

The earlier lowering extracted every round before starting any decoding. Its syndrome waiting
time therefore grew with the total round count. The new lowering extracts and decodes bounded
batches. It retains symbolic loop counts, all measurements, fresh addresses, and the partial
last batch. Source-authored atomic decodes are unaffected.

Let `P` be the actual extraction-round duration, `L` the declared decoder latency, and `K` the
number of complete rounds whose syndrome records fit the classical bandwidth during `L`.
Batch `j` starts at `j*(K*P+L)`, extracts `min(K,n-j*K)` rounds, then decodes their exact records.
The compiler derives `P` from the primitive circuit; it adds no machine cycle parameter.

The resulting sequential upper schedule takes `n*P + ceil(n/K)*L`, with zero work at `n=0`.
Each measured record is decoded within `K*P+L` ns of becoming ready. Consecutive extraction
round starts differ by at most `P+L`. Neither bound grows with the total iteration count.
The resource scheduler may improve this schedule; optimality and preservation of these
maintenance deadlines by every subsequent scheduling transformation are separate obligations.

All three examples have `P=7700 ns`, classical bandwidth 2 bits/us and five rounds at the written
witness. The period is `2*1000 + 100 + 2*1000 + 8*200 + 2*1000` ns: preparation, H, routing,
two-qubit gates and measurement. Every preparation and route also pays its bandwidth.

| File | Decoder latency | Rounds per batch | Final time | Actual maximum syndrome response |
|---|---:|---:|---:|---:|
| rv_maint_round.sysprog | 1500 ns | 1 | 46000 ns | 5300 ns |
| rv_maint_decode.sysprog | 2000 ns | 2 | 44500 ns | 13500 ns |
| ordinary.sysprog | 3000 ns | 3 | 44500 ns | 22200 ns |

Each program explicitly declares its machine and both resource bounds: 4–5 physical qubits,
runtime at least `1700*n` ns, and the concrete upper schedule above. The time lower bound comes
from `n*(100 + 8*200)` gate-ns on one gate service. It applies to every independently admitted
retiming of the same instruction occurrences and does not assume that the upper schedule is optimal.

No Lean module checks the files of this folder.

`ftq_vm/test_streaming_maintenance.py` audits the three compiler outputs with the Python VM.
It checks 93 count/machine instances, 16 failing controls and an error-bearing state entangled
with a spectator. The resource VM validates the same 93 instances with the same times and peaks
and refuses 14 of the controls. It validates the listings with the decodes removed and with the
routes removed, and counts them in the report-only findings `syndrome_never_decoded` and
`gate_without_route` of `protocol_findings`; those two rules are the Python VM's
(`PENDING_SYNDROME`, `ROUTE_REQUIRED`), listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. These are the cases of
`ftq_vm/ocaml/test/cases/streaming_maintenance.cases`. The old delayed listings remain as explicit
counterexamples: they pass resource admission but violate the new response bound.

The existing `IdleMaintenance/bounded_decode_scheduled.sysprog` regression is a schedule of the
five-round instructions of `rv_maint_decode.sysprog` with decoding and extraction overlapped.
It reaches 40500 ns with five qubits (`ftq_vm/test_decode_batching.py`, and a case of
`ftq_vm/ocaml/test/cases/decode_batching.cases` for the resource VM), and retains the 17400-ns
response bound.

This closes bounded response within a compiler-owned maintenance loop. Whole-program coverage
of every live encoded block, maintenance inside arbitrary opaque calls, deadline preservation
under general rescheduling, and universal executable compiler correctness remain unfinished.
The response bound is a scheduling property; it does not by itself establish a logical error rate.

The resource VM validates the three files at 6,000 rounds, where `ordinary.sysprog` has 104,000
instructions. Its run-time bound there is `7700*n + L*ceil(n/K)` ns and its peak is five qubits
(cases of `ftq_vm/ocaml/test/cases/streaming_maintenance.cases`).

## Check this example

Run the [VM regression](../../../ftq_vm/test_streaming_maintenance.py) from the repository root:

```sh
python3 -m unittest ftq_vm.test_streaming_maintenance
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
