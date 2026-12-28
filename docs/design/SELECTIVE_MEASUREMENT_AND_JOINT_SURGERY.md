# Record-selected Pauli factors and joint measurement batches

[Documentation guide](../README.md) · [Surgery windows](CANONICAL_LP_SURGERY.md) ·
[Passes from `.qppm` to `.qec`](QPPM_TO_QEC_PASSES.md) · [Transversal gates](TRANSVERSAL_GATES.md)

Two forms of a Pauli measurement save surgeries on data. In the first, a factor of the measured product is
present only when an earlier outcome is 1; a correction that would need a surgery on the data becomes the
choice of the basis in which an ancilla is read. In the second, several commuting products are measured in one
set of syndrome rounds. Both are written in the program text and lowered by general compiler passes. Neither
needs a new machine service.

## Addition A: record-selected Pauli factors

A factor can carry an exponent that names one record:

| Layer | Form | Meaning |
|---|---|---|
| `.qppm` | `Z data[2]^c[1]`, `Z ancilla[2]^m[4]` | the factor is present if the record is 1 |
| `.qec` | `Z[LogicData[0][2]]^c[lo,hi)` | the factor is present if the parity of the band is 1 |

A `measure` or a `frame` can hold such factors. On one qubit the present factors combine by the exclusive or
of their letters, with the sign +1: X together with a selected Z reads X if the record is 0 and Y if it is 1.
If no factor is present, a measurement writes 0 and changes nothing.

The program must write the record before the factor reads it. An exclusive or of several records is first
written to one record with `parity`. The statement counts as one measurement, and its footprint is the union
of all its factors, present or not.

The ground language of Lean has the same primitive. `measureSel` and `measureSel2` in
`FormalRV/PPM/Syntax/Program.lean` choose the measured product by one parity of earlier outcomes, or by two;
`correct` chooses a frame.

### Two identities

**A π/8 rotation with one surgery on the data.** Injecting a T state for a product P normally needs a Clifford
correction on the data after half of the outcomes. With a selected factor the correction moves into the
readout of the ancilla:

```text
prepare |T> -> ancilla[0]
measure P Z ancilla[0] -> m[0]
measure X ancilla[0] Z ancilla[0]^m[0] -> m[1]
when m[1]: frame P
```

This is the rotation by π/8 about P on each of the four branches.
`FormalRV/PauliRotation/Compiler/ToPPM/TBlock.lean` proves the branches (`tBlock_branch_00` to
`tBlock_branch_11`). No compiler pass writes this form; a program has to contain it.

**A CCZ gate with twisted readouts** (identity CCZ). Let x, y, z be the blocks of a CCZ state and a, b, c the
data qubits:

```text
M(Z_a Z_x) -> ma;  M(Z_b Z_y) -> mb;  M(Z_c Z_z) -> mc
M(X_x  Z_y^mc  Z_z^mb) -> sx
M(X_y  Z_x^mc  Z_z^ma) -> sy
M(X_z  Z_x^mb  Z_y^ma) -> sz
frames:  Z_a^(sx + mb mc)   Z_b^(sy + ma mc)   Z_c^(sz + ma mb)
```

The usual protocol reads x, y and z in the X basis and then applies up to three CZ gates to the data. Here the
three CZ gates are conjugated into the readouts. The three readouts commute with each other and touch only the
blocks of the magic state. For a Toffoli gate the coupling of the target is in X, and the same readouts serve.

The option `--opt ccz-twist`, with `fuse-ccz` or `fuse-toffoli`, makes the compiler write this form (`Rules1`,
`compiler/lib/qppm_to_qec/rules1.ml`).

### Where selected factors are lowered

| Stage | Support |
|---|---|
| Direct lowering `Rules1` (`prepare_qec`) | all of the above. A selected factor may stand on the same logical qubit as one unselected factor of another letter |
| Lean-verified chain (`Qec_lowering.Chain`) | selected factors of the source. The options `ccz-twist` and `batch` belong to `Rules1` alone and select it |
| Staged compiler to `.sysprog` | selected products in a [surgery window](CANONICAL_LP_SURGERY.md#a-window-whose-products-are-under-selectors), one selector for each product; refused in an ordinary merge (`a record-selected factor is an optional R2 extension outside the staged core`) |
| Direct lowering `qec_sys` | the two-qubit gates of a selected factor run under a guard on its record. Refused if a selected factor shares a physical qubit with another factor, except for the pair of letters on one logical qubit |

The option `masked-fixups` writes selected products for the windows: a correction under `when c[..]:` becomes
a measurement of the same products under that outcome as selector.

Time and qubits are charged as if every selected factor were present, as for any guarded statement.

## Addition B: joint measurement batches

Two products that share a data block cannot be measured by two independent surgeries at the same time. If the
products commute, one surgery with a separate helper for each product can measure both in the same rounds. The
statement in `.qec` is:

```text
TEMPLATE NAME = mergebatch P1 & P2 & P3 with ancilla[h,h+3) checks ancilla[k,k+3w) -> c[o,o+3w) commuting=proved
```

`TEMPLATE` is declared in the `codes:` section by a line `canonical_batch base=CODE products=3 ...`, whose
remaining fields are fixed. With `w = 2·rounds`, product `i` owns helper `h+i`, the checks from `k+i·w` and
the outcomes from `o+i·w`, `w` of each. The extraction and the `split` that follow are those of a single merge
over the union of the parents.

### 3.3 What a batch measures

A batch means the products measured one after another, each with its own outcome. Since they commute, the
order does not matter.

### Options

| Option | Effect |
|---|---|
| `merge-batches` | a run of complete surgeries, one directly after the other, becomes one batch |
| `boundary-contacts` | with `merge-batches`: also products that touch one logical qubit in different letters, when they commute overall |
| `batch` | with `ccz-twist`: the three twisted readouts become one batch |

`Merge_batches` (`compiler/lib/qppm_to_qec/merge_batches.ml`) takes a run only if every two products commute
factor by factor: two factors have the same letter, or are proved to act on different logical qubits. With
`boundary-contacts` the anticommuting pairs on the same logical qubit are counted, and their number must be
even. A relation that is not decided ends the run. So do another statement between two surgeries, a selected
factor, and a family merge. A run whose products share no block is left alone, because the scheduler overlaps
independent surgeries anyway.

### Lowering

The staged compiler expands each product as a merge on its own slice, with its own certificate
(`Sysc_expand.expand_batch`). `Sysc_seam_rounds.fuse_batch` then puts them into one loop: trip `s` measures
each product once and then runs round `s` of each parent block once. Two products that touch the same physical
qubit in one round are ordered by the scheduler.

## How it is checked

| Test in `compiler/test` | What it checks |
|---|---|
| `merge_batches.ml` | which runs become a batch, which stay in series, the printed form read back, and a shorter schedule |
| `boundary_contacts.ml` | two products on different boundaries of one patch start together |
| `lp_windows.ml` | windows with selected products, and altered selectors that must be refused |
| `record_fanout.ml` | a row of guarded gates against the same fan-out written with selected factors, on state vectors |

The resource VM has no rule of its own for either form. It checks the physical operations, their guards, and
that a selecting record is decoded before the guard reads it.

## Limits

- The Lean syntax of `.qppm` and `.qec` has no selector on a factor, and its `mergeBatch` has no helper, check
  or outcome bands. The Lean readers have no production for these forms, the exporter to Lean
  (`compiler/lib/export/lean_export.ml`) writes neither a selector nor the bands of a batch, and no theorem
  covers their lowering or the pass `merge-batches`. A stage that uses them must not be exported. The identity
  for the CCZ gate is not proved in Lean.
- No test in `compiler/test` exercises `ccz-twist` or `batch`.
- A batch under a family layout can come from `merge-batches`. The option `batch` refuses a layout.
- The compiler does not model a layout of patches in which the contacts of two products are apart.
- The high-rate surgery that papers on dense codes assume, with more than a thousand products of one block in
  the same rounds, is not a batch. For lifted-product codes it is a [surgery window](CANONICAL_LP_SURGERY.md).
