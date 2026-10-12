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

`StreamingDecode.lean` proves the symbolic timing arithmetic. `SystemStreamingDecodeScope.lean`
connects it to the decoder operation's actual clock and record operands, reusing the canonical
bandwidth and record-partition theorems. `SourceTiming.lean` reads the three emitted files and
proves their clocks and fresh allocation/record addresses for arbitrary counts, including names
that collide with compiler binder prefixes.

`One.lean`, `Two.lean` and `Three.lean` admit the complete files at their five-round witnesses,
prove the printed resource bounds, check every service at every instant, and prove the signed
stabilizer instrument preserves arbitrary code states. They retain all quantum outcomes,
including zero-weight branches. The full protocol certificate checks actual decoder reads;
the quantum circuit projection removes only operations whose kind is `decodeSyndrome`.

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

The compositional continuation is in `LocalBatches.lean`, `FamilyResources.lean`,
`FamilyBounds.lean` and `FamilySSA.lean`. Six saved local contracts cover sizes 1, 1–2 and 1–3
on the three machines. Every contract is read from a single-batch instance of the actual file.
The family proof relocates ancillas and syndrome records into disjoint intervals, shifts the
local schedule, and composes the caller's actual returned leases and retained record history.
Its callers do not re-run the expanded lifetime, protocol, service or SSA checker.

`ClosedFamilyResources.lean` is the reusable admission rule. Its premises concern only the
selected finite prefix, so no fictitious zero-round contract is required beyond the final
partial batch. Its conclusion is the canonical `VerifiedResources.Certificate`, with all six
service axes, the physical qubit capacity and an upper budget. `StreamingBatchTotals.lean`
telescopes the batch sizes to derive exact work without expanding the instruction list.

For every natural round count, the transported batch trace has a proved upper bound of five
qubits and `7700*n + L*ceil(n/K)` ns. Every independently admitted reordering or retiming of
the same instructions needs at least four qubits and `1700*n` ns. `FamilyBounds.lean` reads
both bounds from the parametric resource clauses in the three files and proves the actual
machine/header binding. It also instantiates one billion rounds by applying the symbolic
theorem; it does not generate or simulate a billion-round trace. The lower bound is a work
floor and need not be tight. The constructed upper schedule does not claim optimality.

`FamilySSA.lean` proves global historical SSA by composing local uniqueness and fresh name
intervals. Released ancillas remain in the allocation history. This is distinct from the
five-qubit live-space bound: fresh virtual identities do not require simultaneously live
physical qubits.

The resource VM validates the three files at 6,000 rounds, where `ordinary.sysprog` has 104,000
instructions. Its run-time bound there is `7700*n + L*ceil(n/K)` ns and its peak is five qubits
(cases of `ftq_vm/ocaml/test/cases/streaming_maintenance.cases`).

`SourceExpansion.lean` now proves the complete parsed nested source expands for every round
count, including zero rounds and partial final batches. Its fixed fuel bound limits syntax
depth, not the iteration count. `SourceAgreement.lean` proves that all evaluated instruction
fields agree with the previously certified batches, including decoder payloads, start times,
workspace, record traffic, controls and operand endpoints. This is evaluated equality: the
materializer intentionally retains closed arithmetic expressions in the raw syntax.

The reusable `PayloadNormalization.lean` and `EvaluatedTrace.lean` rules prove that this
evaluation preserves the canonical lifetime and protocol runs, all six service demands,
factory admission, completion, work and historical SSA. Unsupported operations remain
unsupported. Certificate transport reuses the original physical proof without replaying a
large trace and does not introduce another resource checker.

`SourceResources.lean` connects the actual file's gadget table and declared data width,
the complete source expansion, its machine/header binding, historical SSA and the authored
upper budget for every natural round count. Its lower theorem applies to every independently
admitted reordering or retiming of the actual source-expanded instructions. A billion-round
instance follows directly from the symbolic theorem without expansion. The three written
five-round quantum certificates remain separate: these new source/resource theorems do not
establish general scheduler deadline preservation, whole-program maintenance coverage, or
universal executable QEC compiler quantum correctness.

## Check this example

Run the [VM regression](../../../ftq_vm/test_streaming_maintenance.py) from the repository root:

```sh
python -m unittest ftq_vm.test_streaming_maintenance
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
