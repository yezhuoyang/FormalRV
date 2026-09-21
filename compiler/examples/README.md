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

`14_checked_general_code.qppm` declares its own code — the [[5,1,3]] code, every
generator a mixed row — in a `codes:` block using the `.qec` grammar, and selects
it with `code FiveQubit d=3`. Rows are signed Pauli words (`-X[0]Z[1]Y[2]`); a CSS
row is the uniform special case. Extraction of a mixed row uses an ancilla-controlled
CNOT/CY/CZ ladder read in X; a negative row prepares the ancilla in the opposite
eigenstate so the measured observable is the signed row.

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

`04_checked_measurement.qppm` and `05_checked_loop.qppm` exercise executable Lean translation
validation. The latter keeps a symbolic loop and supplies `witness n=3` for a pointwise check.
The export command writes the actual source/target ASTs, the associated `.qec` text, and an
optional kernel proof obligation:

```sh
mkdir -p _scratch
dune exec bin/export_lean.exe -- examples/04_checked_measurement.qppm \
  _scratch/CheckedMeasurement.lean --certificate
```

From the repository root, build `FormalRV.Compile.ValidationTraversal`, then run
`lake env lean compiler/_scratch/CheckedMeasurement.lean`. A generated obligation becomes
a certificate only after Lean accepts it. The source parser, exporter, and text/AST association
remain explicit trust boundaries; a witness certificate does not prove all parameter values.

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

`31_checked_descending_return.qppm` exercises a descending loop that repeatedly overwrites a
fixed classical slot. Its caller reads the final trip's final measurement round and measures
an imported magic port. `descending_return.ml` also checks nested writers, multiple writes,
and refusals for uncertain or varying footprints. Lean artifact checks are in
`FormalRV/Examples/CompilerExport/CheckedDescendingReturn.lean`.

`32_checked_descending_nested.qppm` nests an ascending loop of length `i + 1` inside a
source descending loop, then allocates and measures a fresh caller ancilla. The emitted
counter retains unused allocation slots between unequal iterations. `GeneratedDescendingDispatch`
certifies the common compiler result for every `n`; `CheckedDescendingNested` checks saved
source/target association and rejects reused counters, missing magic or plus preparation,
and missing merge declarations.
