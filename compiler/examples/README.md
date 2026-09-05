# Worked QPPM to QEC examples

`jointZZ.qppm` defines a gadget measuring a joint logical Z product, calls it
twice on overlapping data blocks, and measures logical Z on the first block.
All three measurements are nondestructive. Calls remain calls, and each call
receives fresh ancilla and measurement-record bands.

The `.qppm` is source. The `.qec` is the generated logical QEC description;
`.sysprog` expands its operations into physical Clifford circuits and system
calls. Existing generated files can predate the compiler and are not evidence
of successful regeneration or a correctness proof.

From the compiler directory, after loading `ocamlenv.sh`:

```sh
dune build
dune runtest
dune exec test/qec_corpus.exe -- examples
```

The last command audits the QPPM to QEC pass without expanding physical
schedules. To inspect fresh outputs in a temporary directory:

```sh
dune exec bin/main.exe -- qec examples/jointZZ.qppm -o /tmp/jointZZ.qec
```

That command writes both `/tmp/jointZZ.qec` and `/tmp/jointZZ.sysprog`. Use a
suitable temporary path on Windows. It does not update this directory.

## What the QEC program declares

`codes:` contains the selected base code's physical length, logical dimension,
stabilizers, and logical representatives. `LogicData[block][logical]` selects a
logical qubit within a data block; `LogicalAncilla[block][logical]` selects an
encoded helper such as a magic-state port. `ancilla[lo,hi)` denotes **physical**
virtual ancillas, and is present already at the QEC level.

A canonical product measurement explicitly allocates one surgery data ancilla,
prepares it in `|+>`, and allocates fresh check ancillas for every round. For a
three-round seam the beginning has this shape:

```text
alloc ancilla[0,1)
prepare |+> -> ancilla[0,1)
alloc ancilla[1,7)
merged2 LogicDataMerged0 = merge Z[LogicData[a][0]] Z[LogicData[b][0]] with ancilla[0,1) checks ancilla[1,7) -> c[0,6) commuting=proved
```

The dependent merged-code descriptor records the distinct parent blocks, their
checks, and the checks `P*X[a]` and `X[a]` on the surgery ancilla. Check eigenvalue
signs are supplied by decoded outcomes. The last pair's XOR is the measured
product's outcome. The parent-code extraction instruction names its physical
ancilla band and syndrome destination; decodes name their input bands. Splitting
measures and removes the surgery ancilla in Z, without inserting a data Pauli
correction. Any algorithmic correction is an explicit source-conditioned frame.

The number of factors need not equal the number of parent blocks. Physical
width is the sum of distinct parent widths plus one; logical dimension is
`sum(k)-rank(P_mod_base_checks)`. Identity products have rank zero. Merged
fault-tolerant distance is unclaimed. A mixed-axis parametric site whose factors
are not statically proved to commute carries `commuting=required`; it remains a
proof obligation, not a compiler success certificate.

The implementation uses validated CSS stabilizer data and virtual addresses,
including multiple logical qubits in one block. It does not assume surface-code
geometry. Non-CSS codes need a separate general stabilizer-code adapter.

## Validation and proof boundary

`test/surgery_semantics.ml` executes actual generated circuits and compares
quantum channels against independent ideal calculations. It covers Pauli
products, nondestructive singleton measurement, signed logical Y, T/T-dagger
injection under the ideal magic-factory contract, encoded Y preparation, and
classical outcome propagation. Mutated preparation and controlled-Pauli gates
must fail. The test code also checks resource descriptors and malformed base
code declarations.

The Lean development and remaining proof obligations are documented in
[FormalRV/Compile/README.md](../../FormalRV/Compile/README.md). These tests do not
constitute an end-to-end Lean proof of the OCaml compiler, general decoding, or
fault tolerance. Repository `.sysprog` snapshots have not all been regenerated
as part of the QPPM to QEC review.
