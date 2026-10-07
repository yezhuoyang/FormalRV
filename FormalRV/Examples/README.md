# Worked examples

[Project overview](../../README.md) · [Compiler](../../compiler/README.md) · [VM](../../ftq_vm/README.md)

Small programs explain one obligation at a time: what a quantum gadget does,
what compilation preserves, or which resources a machine must supply. A component
example is not a reproduction of a paper's complete algorithm.

## Start here

| Learn about | Example | What to look for |
|---|---|---|
| A gate and its specification | [Pauli source](Pauli/Pauli.prog), [proof](Pauli/Proof.lean) | `X(0)` changes the specified bit from `v` to `1 ⊕ v` |
| Hoare composition | [Primer source](Primer/primer.prog), [proof](Primer/Proof.lean) | Three controlled-X gates swap two qubits; the main README derives the triple |
| More space versus less time | [FTQVM](FTQVM/README.md) | Compare two schedules on explicit machines |
| Preparation bandwidth | [AncillaPreparation](AncillaPreparation/README.md) | At 20 qubits/μs and 400 ns per reset, each batch contains at most 8 qubits |
| Local versus global memory | [CallMemory](CallMemory/README.md) | Calls reserve private memory throughout their declared span |
| Decoder bottlenecks | [DecodeResponse](DecodeResponse/README.md) | One decoder serializes jobs; two can overlap them |
| Magic states and other services | [GadgetServices](GadgetServices/README.md), [CallStorage](CallStorage/README.md) | Factory workspace and returned states are separate obligations |
| Measurements and conditional execution | [GuardedInstrument](GuardedInstrument/README.md) | Preserve the recorded outcome and its effect on the quantum state |
| Paper components | [GE2021Preparation](GE2021Preparation/README.md), [GE2021Round](GE2021Round/README.md) | Check one actual paper gadget without claiming a full-paper result |

## A one-gate proof

The [Pauli program](Pauli/Pauli.prog) applies `X(0)` to a register of size `n`.
Its specification requires `0 < n ≤ dim` and quantifies over `v < 2`:

```math
X|v\rangle=|1\oplus v\rangle
\quad\Longrightarrow\quad
\{|v\rangle_{q[0]}\}\ X(0)\ \{|1\oplus v\rangle_{q[0]}\}.
```

Other wires are unchanged. The source-level cost is one Clifford operation.
The physical schedule has additional machine-dependent obligations; the logical
count alone does not establish them.

From the repository root, after installing the pinned Lean toolchain:

```sh
lake exe cache get
lake build FormalRV.Examples.Pauli.Proof FormalRV.Examples.Pauli.Resource
lake build FormalRV.Examples.Pauli.PPMSpecSat
```

These targets check the source specification, source resource counts, and compiled
PPM specification. Read their hypotheses before transferring the claim to another
parameter point or machine.

## A resource calculation you can check by hand

In [CallMemory](CallMemory/README.md), `delayedPair` allocates two qubits for
1,000 ns but reserves two private slots for its full 2,000 ns call.
Two calls starting 1,000 ns apart therefore have:

| Quantity | Peak | Why |
|---|---:|---|
| Physical ancillas | 2 | The allocation intervals only touch |
| Reserved private slots | 4 | The call intervals overlap |

The VM tests both values and rejects understated bounds:

```sh
python -m unittest ftq_vm.test_call_memory ftq_vm.test_ancilla_preparation
```

Each example's README links its own proof and available regression. A negative
control is deliberately invalid: its expected result is a specific refusal.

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
