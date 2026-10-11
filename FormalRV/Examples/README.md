# Worked examples you can check by hand

[Project overview](../../README.md) · [Compiler](../../compiler/README.md) · [VM](../../ftq_vm/README.md)

Start with a small state or a short schedule, calculate its result, then compare
that calculation with a proof or the independent VM. The examples use explicit
test assumptions; none is a substitute for a paper's complete algorithm.
Commands run from the repository root unless a guide says otherwise.
Commands of the form `python -m ftq_vm.sysprog`, `run-sysprog` and `ftq_vm.guard_paths` run the
Python VM, a test oracle that is to be retired once its rules are ported; the evaluator of record is
the OCaml VM, `python -m ftq_vm run-symbolic` ([VM guide](../../ftq_vm/README.md)).

## Complete algorithm walkthroughs

These longer guides connect the entire calculation to the actual program and
its proof evidence. Each states its register layout, works through a concrete
input, proves the general result, derives resource counts and gives reproduction
commands. The compiled stages have their own clearly stated proof boundaries.

| Algorithm | Mathematical development | System features |
|---|---|---|
| [Deutsch–Jozsa with a parity oracle](DJ/README.md) | Phase kickback, interference, exact output probabilities and measurement/reset | Loops, oracle calls, classical records and compiled PPM proof boundaries |
| [Cuccaro ripple-carry adder](Cuccaro/README.md) | Boolean gate identities, carry invariants, reverse cleanup and modular addition | Composable gadgets, coherent arithmetic and costs derived from the same circuit |

For shorter introductions to individual gates and error budgets, start with the
[quantum primer](Primer/README.md).

## Feature map

The four main guides contain short programs, input assumptions, worked results,
reproduction commands and deliberately failing variants.

| Feature | Worked example | Check by hand |
|---|---|---|
| `.prog` specifications and Hoare composition | [Quantum primer](Primer/README.md) | Follow both CX gates and simplify XOR |
| `.qppm` measurement and feedback | [Quantum primer](Primer/README.md) | Square branch amplitudes; verify the conditional X resets the qubit |
| Approximation and logical error | [Quantum primer](Primer/README.md) | Add per-rotation errors and the declared noise contributions |
| Semantic compiler optimizations | [Quantum primer](Primer/README.md) | Check H–CX–H on all four basis states, including phases |
| Encoded blocks and parallel lattice surgery | [Parallel surgery below](#parallel-surgery-by-hand) | One seam, two independent parities, four possible outcomes |
| Multiple codes, transfer and correlated streaming | [Code choices below](#code-selection-and-correlated-streaming) | Count physical data qubits and track a coherent superposition |
| Preparation, release and retired identities | [System-call guide](SystemAudit/README.md) | Count overlapping live intervals, not all names ever used |
| Routing, readout, decoding and feedback readiness | [System-call guide](SystemAudit/README.md) | Add dependency latencies before using an output |
| Magic factories and workspace | [System-call guide](SystemAudit/README.md) | Data + output + workspace gives four peak qubits |
| Classical parity and bandwidth | [System-call guide](SystemAudit/README.md) | Two inputs plus one output make three transferred bits |
| Gate slots, bandwidth and decoder contention | [Scheduling comparisons](SystemScheduling/README.md) | Compare overlapping reservations with machine capacities |
| Loops and retained calls | [Scheduling comparisons](SystemScheduling/README.md) | Count trips and account for shared operands |
| Private memory and returned qubits | [Scheduling comparisons](SystemScheduling/README.md), [call memory below](#physical-memory-and-call-reservations) | Distinguish live storage, reserved slots and caller cleanup |
| Runtime guards and selector transfers | [Conditional paths below](#conditional-paths) | Enumerate four paths; keep mandatory selector traffic |
| Error-correction maintenance and bounded decoding | [Maintenance below](#maintenance-and-partial-batches) | Partition five rounds into batches of 2, 2 and 1 |
| Upper bounds, lower bounds and negative controls | [Proof scope](SystemScheduling/README.md#upper-bounds-lower-bounds-and-proof-scope) | Distinguish a feasible schedule from an unavoidable-work bound |

**A useful routine:** identify the state or machine assumptions, calculate the
result without a checker, then run the linked command. For a negative control,
identify the violated inequality or dependency before reading its diagnostic.
Source semantics, QEC structure and physical resource admission are separate
claims; each guide states which one its evidence supports.

## Parallel surgery by hand

The [QEC batch](QECLanguage/merge_batch.qec) uses four Surface `[[9,1,3]]` blocks.
Here is its program, with the code declarations supplied by the complete file:

```python
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][0]] with anc[0,10)
  extract T0[0][0] rounds=3 -> c[0,96)
  Z[P[0][0]] Z[P[1][0]] Z[P[2][0]] Z[P[3][0]] = split T0
  decode rounds=3 c[0,96)

resource { merges: 1, ppms: 2, ppmrank: 2, extracts: 1, decodes: 1, allocs: 1 }
```

**Logical calculation.** Measure Z parity on logical qubits 0–1 and 2–3.
For the ideal input consisting of four logical plus states, all 16 basis
strings have amplitude 1/4. Outcome `(0,0)` selects `0000`, `0011`, `1100`,
and `1111`, so

```math
\Pr[(0,0)]=4\times(1/4)^2=1/4.
```

After normalization, the explicit four-qubit state is

```math
\frac{|0000\rangle+|0011\rangle+|1100\rangle+|1111\rangle}{2}
=\frac{|00\rangle+|11\rangle}{\sqrt{2}}
 \otimes\frac{|00\rangle+|11\rangle}{\sqrt{2}}.
```

The other three parity pairs also have probability 1/4. This is a calculation
of the intended logical measurement; it does not construct the physical surgery circuit.

**Structural calculation.** There is one batch statement, two Pauli products
and two independent parity constraints. That gives **1 seam, 2 products, rank 2**,
not two sequential seams. The four blocks have `4 × 9 = 36` data qubits.
The typed reader's abstract check model allocates `3 × (4 × 8) = 96` syndrome
cells. This counts operand-code checks; a physical merged code needs its own
seam/boundary-check construction. Ten reserved ancilla identities and a declared
distance of three do not prove sufficient helpers or preserved distance.

The [source-bound proof](QECLanguage/Proof.lean) checks the batch shape and the
three structural counts. The [typed reader](../QParamQEC/File.lean) checks
addresses, live allocation coverage, disjointness, independence and the written
resource claims. Physical concurrency additionally needs nonconflicting gates,
fresh helpers and enough services; the [system example](PublicFrames/README.md)
shows how overlapping reservations are checked.

The following target checks the saved batch shape and counts:

```sh
lake build FormalRV.Examples.QECLanguage.Proof
```

## Physical memory and call reservations

In [CallMemory](CallMemory/README.md), `delayedPair` allocates two qubits for
1,000 ns but reserves two private slots for its full 2,000 ns call.
Two calls starting 1,000 ns apart therefore have:

| Quantity | Peak | Reason |
|---|---:|---|
| Physical ancillas | 2 | The live allocation intervals only touch |
| Reserved private slots | 4 | The call intervals overlap for 1,000 ns |

A machine may fit the primitive allocations and still fail the call contract.
The related [returned-storage example](SystemScheduling/README.md#4-returned-storage-and-caller-cleanup)
shows the opposite boundary: a returned qubit stays physically allocated until
the caller releases it.

```sh
python -m unittest ftq_vm.test_call_memory
```

## Conditional paths

The [fast guarded schedule](GuardedScheduling/fast.sysprog) has two independent
measurement-controlled branches. One branch's exact body fragment is:

```python
@0 ns     measure basis=Z data[0] -> c[0]
@300 ns   c[0] -> decode_syndrome rounds=1
@1000 ns  c[0] -> pauli_frame_update
when c[0]:
  @1500 ns  H data[2]
```

The selector-transfer form of `pauli_frame_update` has no Pauli operand here.
It reads the decoded control record before the decision. It takes 500 ns;
the optional H takes 1,000 ns. The second branch has the same timing on other
qubits and records. Thus each taken branch takes
**300 + 700 + 500 + 1,000 = 2,500 ns**.

There are four syntactic paths: neither H, the first, the second, or both.
Both selector transfers occur even on the path that skips both H gates.
With two gate slots the longest path is **2,500 ns**. The separately scheduled
[one-slot variant](GuardedScheduling/gates_one.sysprog) serializes the H gates,
giving **3,500 ns**. Both use four resident physical qubits.
This is worst-path resource accounting, not an average over measurement outcomes.

```sh
python -m ftq_vm.guard_paths FormalRV/Examples/GuardedScheduling/fast.sysprog
python -m ftq_vm.guard_paths FormalRV/Examples/GuardedScheduling/gates_one.sysprog
```

The bounded path auditor checks **4 paths** for each file. The ordinary detailed
executor does not run retained guards. [The full guide](GuardedScheduling/README.md)
explains selector readiness, private branches, negative controls and the separate
quantum/record-ordering proofs.

## Maintenance and partial batches

The [maintenance example](StreamingMaintenance/rv_maint_decode.sysprog) checks
a declared `[[4,2,2]]` block for five rounds. Its primitive schedule takes
**7,700 ns per round**. A decoder job takes **2,000 ns**, and the selected batch
size is **two rounds**. The last batch must still execute:

| Batch | Rounds | Extraction time | Decode time |
|---|---:|---:|---:|
| First | 2 | 15,400 ns | 2,000 ns |
| Second | 2 | 15,400 ns | 2,000 ns |
| Last | 1 | 7,700 ns | 2,000 ns |
| **Total** | **5** | **38,500 ns** | **6,000 ns** |

So the saved schedule finishes in **44,500 ns**, with **5 peak physical qubits**.
It declares ten ancilla identities across the rounds; fresh names do not imply
ten simultaneous ancillas. In general this particular sequential batching policy
has upper time `n × P + ceil(n / K) × L`, where `P` is the round time, `K` the
batch size and `L` the decoder latency. At zero rounds it does zero work.

The proved response bound is `K × P + L = 17,400 ns` for this machine; the
saved five-round execution has a tighter observed maximum response of 13,500 ns.
Neither is a logical-error-rate estimate. The separate gate-work floor is
`5 × 1,700 = 8,500 ns`, not a claim that the 44,500 ns schedule is optimal.

```sh
python -m ftq_vm.sysprog FormalRV/Examples/StreamingMaintenance/rv_maint_decode.sysprog
```

[The maintenance guide](StreamingMaintenance/README.md) derives the round cost,
all-count bounds and decoder-response theorem. Removing the final partial batch
would lose a required round; releasing old helpers permits storage reuse but
does not permit reuse of their retired virtual identities.

## Code selection and correlated streaming

The [multiple-code walkthrough](../../compiler/examples/multicode/README.md)
assigns two logical blocks to Steane `[[7,1,3]]` and one to Surface `[[25,1,5]]`.
Count **7 + 7 + 25 = 39 resident data qubits** before adding surgery helpers,
preparation or factory workspace. Logical-qubit count alone would miss this cost.

Its streaming example copies a *Z correlation* onto a helper, applies Z there,
then removes the branch by X measurement and feedback. For the concrete input
with amplitudes 3/5 and 4/5, the three ideal states are:

```math
\frac35|0\rangle+\frac45|1\rangle
\ \longmapsto\ \frac35|00\rangle+\frac45|11\rangle
\ \longmapsto\ \frac35|0\rangle-\frac45|1\rangle.
```

Check normalization by `9/25 + 16/25 = 1`. The intermediate state has no
`01` or `10` component; it is not the tensor product of two copies of the input.
Both encoded blocks remain allocated while the correlation exists. The linked
guide supplies the actual PPM instructions, layout, machine and compilation
commands, and identifies the remaining multi-family compiler proof obligations.

## How the files fit together

A folder may contain an authored source, generated stages, a machine description,
and Lean proofs. Some examples begin directly at `.qec` or `.sysprog`; some are
libraries without an executable entry point. See [Cuccaro](Cuccaro/README.md) for
why an empty program body does not certify every gadget in a library.

Program stages may be folders. Use the shared reader, which respects their `sources`
build list, to view the complete program:

```sh
python -X utf8 scripts/program_sources.py join FormalRV/Examples/Pauli/Pauli.prog
```

[System specifications](SYSTEM_SPECIFICATIONS.md) explains units, named gadget
contracts and program bounds. Budgets are claims supplied to a checker. A successful
parse or a generated listing does not prove those claims.

## Compiler regression corpus

[CORPUS_MANIFEST.tsv](CORPUS_MANIFEST.tsv) records expected outcomes for the QPPM
corpus. `compile` entries must compile; `refuse` entries must fail with their recorded
diagnostic; `control` entries preserve an intentionally different artifact.
Some outputs are specialized fixtures rather than complete QEC-to-system compilations.

With the OCaml environment configured, run from `compiler/`:

```sh
dune runtest
dune exec test/qec_corpus.exe -- ../FormalRV/Examples --manifest ../FormalRV/Examples/CORPUS_MANIFEST.tsv --check
```

Use the [compiler guide](../../compiler/README.md) for regeneration. Keep preview
output in `compiler/_scratch/`; review it before replacing any generated stage.
Shared theorems belong beside their definitions, not in a second example copy.
