# Examples: small programs checked by hand, by Lean and by the resource VM

[FormalRV](../../README.md) · [Paper audits](../Audit/README.md) · [Compiler](../../compiler/README.md) · [Resource VM](../../ftq_vm/README.md)

Small programs whose results you can work out by hand and then compare with a Lean proof or with the
resource VM. Each example states its test machine and assumptions; a passing example is a component check,
not a paper result. Commands run from the repository root unless a guide says otherwise.

## Complete walkthroughs

Each guide follows one program from its source and specification to the evidence for it: the register
layout, a worked input, the general proof, the resource counts and the commands that check them.

| Guide | What it works through | Layers and evidence |
|---|---|---|
| [Measure and reset](MeasureReset/README.md) | One logical qubit measured and reset: measure, then X when the record is 1. The shortest complete path through every layer | `.prog` → `.qppm` → `.qec` (Surface `[[9,1,3]]`) → `.sysprog`, validated by the VM at 18 qubits and 36,875 ns; the Lean proofs are the Primer's `mz` gadget proofs |
| [Teleportation](Teleportation/README.md) | The state after every gate and every measurement, as a Hoare proof on kets for an unknown qubit | The density semantics of the circuit in Lean; the proof as an interactive page in Python |
| [Quantum primer](Primer/README.md) | Four short gadgets: move a qubit with two CX gates; measure, record and reset; compose rotations with an error budget; fuse H–CX–H | `.prog` specifications and Hoare composition, `.qppm` feedback, approximation error, a semantic compiler optimization |
| [Deutsch–Jozsa with a parity oracle](DJ/README.md) | Phase kickback, interference, exact outcome probabilities, measurement and reset, proved for every mask | Loops, oracle calls and classical records; the compiled `.qppm` and its proof boundary |
| [Cuccaro ripple-carry adder](Cuccaro/README.md) | Gate identities, carry invariants, reverse cleanup and addition modulo 2^n, proved for every width | Composable gadgets, coherent arithmetic, costs derived from the same circuit |
| [System programs by hand](SystemAudit/README.md) | Preparation and release, routing, decoding and feedback, a classical parity, a factory's workspace, overlapping demand | `.sysprog` on an illustrative machine, checked by the VM |
| [Scheduling](SystemScheduling/README.md) | Gate slots and bounded loops, decoder contention, retained calls, returned storage, upper and lower bounds | `.sysprog` on a test machine, checked by the VM |

## Feature map

Where to see each feature worked out, and the number to check by hand before running the checker.

| Feature | Worked example | Check by hand |
|---|---|---|
| `.prog` specifications and Hoare composition | [Primer](Primer/README.md) §1 | Follow both CX gates and simplify the XOR |
| `.qppm` measurement and feedback | [Primer](Primer/README.md) §2, [Measure and reset](MeasureReset/README.md) | Square the branch amplitudes; the conditional X resets the qubit |
| Approximation and logical error | [Primer](Primer/README.md) §3 | Add the per-rotation errors and the declared noise contributions |
| Semantic compiler optimizations | [Primer](Primer/README.md) §4 | H–CX–H on all four basis states, phases included |
| Encoded blocks and parallel lattice surgery | [Parallel surgery](#parallel-surgery-by-hand) below | One seam, two independent parities, four outcomes of probability 1/4 |
| Multiple codes, transfer and correlated streaming | [Multiple codes](../../compiler/examples/multicode/README.md) | 7 + 7 + 25 = 39 resident data qubits before helpers, preparation or factories |
| Preparation, release and retired identities | [System programs](SystemAudit/README.md) §1 | Count overlapping live intervals, not every name ever used |
| Routing, readout, decoding and feedback readiness | [System programs](SystemAudit/README.md) §2 | Add dependency latencies before an output is used |
| Magic factories and workspace | [System programs](SystemAudit/README.md) §3 | Data + output + workspace gives four peak qubits |
| Classical parity and bandwidth | [System programs](SystemAudit/README.md) §2 | Two inputs plus one output make three transferred bits |
| Gate slots, bandwidth and decoder contention | [Scheduling](SystemScheduling/README.md) §1–2 | Compare overlapping reservations with the machine's capacities |
| Loops and retained calls | [Scheduling](SystemScheduling/README.md) §1, §3 | Count trips and account for shared operands |
| Private memory and returned qubits | [Call memory](CallMemory/README.md), [Scheduling §4](SystemScheduling/README.md#4-returned-storage-and-caller-cleanup) | Two calls 1,000 ns apart: 2 live ancillas, 4 reserved private slots |
| Runtime guards and selector transfers | [Guarded scheduling](GuardedScheduling/README.md) | Four paths; 2,500 ns with two gate slots, 3,500 ns with one; selector transfers occur on every path |
| Error-correction maintenance and bounded decoding | [Streaming maintenance](StreamingMaintenance/README.md) | Five rounds in batches of 2, 2 and 1: 5 × 7,700 + 3 × 2,000 = 44,500 ns |
| Upper bounds, lower bounds and negative controls | [Scheduling](SystemScheduling/README.md#upper-bounds-lower-bounds-and-proof-scope) | Tell a feasible schedule from a bound on unavoidable work |

Work out the result without a checker, then run the linked command; for a negative control, name the
violated inequality or dependency before reading the diagnostic. Source semantics, QEC structure and
physical resource admission are separate claims, and each guide says which one its evidence supports.
[System specifications](SYSTEM_SPECIFICATIONS.md) explains units, named gadget contracts and program
bounds: budgets are claims supplied to a checker, and a parse or a generated listing does not prove them.

## Parallel surgery by hand

[`QECLanguage/merge_batch.qec`](QECLanguage/merge_batch.qec) measures two Z parities on four Surface
`[[9,1,3]]` blocks in one batch:

```
program[q: 4, c: 96, anc: 10] (Surface[4] P):
  alloc anc[0,10)
  batched2 T0 = mergeBatch Z[P[0][0]] Z[P[1][0]] & Z[P[2][0]] Z[P[3][0]] with anc[0,10)
  extract T0[0][0] rounds=3 -> c[0,96)
  Z[P[0][0]] Z[P[1][0]] Z[P[2][0]] Z[P[3][0]] = split T0
  decode rounds=3 c[0,96)

resource { merges: 1, ppms: 2, ppmrank: 2, extracts: 1, decodes: 1, allocs: 1 }
```

On four logical `|+⟩` states every outcome pair has probability 1/4; outcome `(0,0)` leaves
`(|00⟩+|11⟩)/√2 ⊗ (|00⟩+|11⟩)/√2`. Structurally this is one seam, two products and rank 2, not two
sequential seams, on 4 × 9 = 36 data qubits and 3 × (4 × 8) = 96 syndrome cells. This is the intended
logical measurement; it does not construct the physical merged code, and ten ancilla names and a declared
distance of 3 do not prove enough helpers or a preserved distance. [`QECLanguage/Proof.lean`](QECLanguage/Proof.lean)
proves the shape and the three counts (`batch2_is_one_seam`, `batch2_measures_two_products`,
`batch2_products_are_independent`); the [typed reader](../QParamQEC/File.lean) checks addresses, allocation,
disjointness, independence and the written resource line.

## The other folders

The Examples folder has about 140 subfolders. Apart from the guides above, most are regression fixtures for
one compiler or VM feature, with a short README when they have one; find one by feature with
`python3 scripts/codemap/codemap.py search "<feature>"` rather than by browsing.

| Kind | Folders | Checked by |
|---|---|---|
| Algorithm examples without a guide | `Grover`, `Lookup`, `MeasAdder`, `Shor`: source, stages, parsed rows, proofs, costs and `ArtifactIsTheCompilation`; paper audits import their proofs | `lake build FormalRV.Targets.Examples` |
| One construct each | `Pauli`, `PauliSeq`, `PauliLoop`, `PauliCond`, `PauliCall`, gathered by `PauliLadder.lean` | the same target |
| Compiler output in Lean | [`CompilerExport`](CompilerExport/README.md): fixtures the OCaml tests export, with checks over them | the same target and the compiler tests |
| QEC-layer regressions | `QECLanguage`, `ResourceComposition`, `GlobalCapacity`, `CallSummaries`, `SourcePasses` and others: small `.qppm` and `.qec` cases | their Lean modules and the compiler tests |
| Compiler corpus | 51 `.qppm` sources across these folders, registered in [`CORPUS_MANIFEST.tsv`](CORPUS_MANIFEST.tsv): 36 must compile, 6 must refuse with their recorded diagnostic, 9 are controls | `compiler/test/export/qec_corpus.ml` |
| `.sysprog` regressions | About 80 folders (calls, lifetimes, guards, frames, routing, extraction, maintenance, decoding), read as cases by `ftq_vm/ocaml/test/cases/*.cases` | `dune runtest --root ftq_vm/ocaml` |
| GE2021 components | `GE2021Round`, `GE2021Readout`, `GE2021Preparation`, `GE2021PreparationShared`, `GE2021Masked`, `GE2021Const`: distance-27 components of GE2021 at small witnesses, each with its own README | the VM's `ge2021_*` cases and the staged compiler's corpus |
| Gadget libraries | `Cuccaro`, `ModMult`, `Gidney`: no program entry point, so a program-level check does not certify their gadgets ([Cuccaro](Cuccaro/README.md) explains why) | the corpus |

## How to run

```
lake build FormalRV.Targets.Examples                  # the Lean proofs of the examples
dune runtest --root ftq_vm/ocaml                      # the resource VM's cases, which read the example listings
python3 -m ftq_vm run-symbolic PATH.sysprog --json    # the resource VM on one listing
python3 scripts/program_sources.py join FormalRV/Examples/DJ/DJ.prog   # a stage's complete text
```

and, from `compiler/` with the OCaml environment set up ([compiler guide](../../compiler/README.md)):

```
dune runtest
dune exec test/export/qec_corpus.exe -- ../FormalRV/Examples --manifest ../FormalRV/Examples/CORPUS_MANIFEST.tsv --check
```

Most program stages are folders (a header, one file per gadget and its specification, and a `sources`
build list); read them only through the shared reader, as above. Some guides run `python3 -m ftq_vm.sysprog`,
`run-sysprog` or `ftq_vm.guard_paths`: that is the Python VM, a test oracle to be retired; the evaluator of
record is the OCaml VM, `run-symbolic`. Keep compiler previews in `compiler/_scratch/` and review them
before replacing a generated stage.
