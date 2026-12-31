# Cat-state measurement on high-rate blocks

[Documentation guide](../README.md) · [Transversal gates](TRANSVERSAL_GATES.md) ·
[Clifford frames](CLIFFORD_FRAME_PBC.md) · [Premise layer](PREMISE_LAYER.md) ·
[IonQ audit](../../FormalRV/Audit/IonQ/README.md)

On a block with many logical qubits, a logical Pauli product can be measured without surgery. A verified cat
state is coupled to one physical representative of the product, once in each syndrome cycle, and the outcome
is voted over the cycles. The `.qec` language has a statement for this, `catmeasure`, for every CSS code. Its
first user is the IonQ audit (arXiv:2609.05625, on the Walking Cat architecture of arXiv:2604.19481), whose
memory code `[[102, 22, 9]]` holds 22 logical qubits a block.

## A. The declaration and the statement

A `cat` declaration stands beside the code in `codes:`. It lists logical products of one block, each with a
physical representative. `weight` is the largest number of qubits of a cat state and `verify` the number of
its verification rounds. From `compiler/test/qec_to_sys/cat_measure.ml`, on the code `[[6, 2, 2]]`:

```text
cat Six on SixTwoTwo weight=4 verify=2:
  gives[0] X[0] = X[0]X[2]X[4]
  gives[1] Z[1] = Z[1]Z[3]Z[5]
  gives[2] Y[0] = - Y[0]Y[2]Y[4]
```

One statement measures one or more products on one block, or on two:

```text
Six W0 = catmeasure X[LogicData[0][0]] & Z[LogicData[0][1]] on LogicData[0]
    with ancilla[0,16) rounds=3 -> c[0,2) commuting=proved disjoint=proved
decode rounds=3 c[0,2)

Six+Six W1 = catmeasure X[LogicData[0][0]] Z[LogicData[1][1]] & Z[LogicData[0][1]]
    on LogicData[0], LogicData[1] stitch=2
    with ancilla[0,28) rounds=3 -> c[0,3) commuting=proved disjoint=proved
```

(each statement is one line in a file). The parts of a statement:

- **Ancilla.** The statement owns its cat qubits, and no `alloc ancilla` precedes it. The band holds `2 W`
  qubits for each product and block, and `2 K` for each stitch.
- **Outcome.** One bit for each product, then one more bit for each product on both blocks. The `decode` that
  follows votes over the cycles.
- **Stitch.** A product on two blocks has one cat state at each block, joined by `stitch=K` Bell pairs. When
  the parity of the stitch is 1, the coupling leaves the first block's representative on the data. This is a
  known Pauli flip, so the statement writes the parity to the second bit, and a frame update under that bit
  must follow.

### Admission

`Qec_cat_measure_certificate.validate` checks declarations and statements from the declared codes alone.

| Condition | Content |
|---|---|
| A-C0 | the code is declared, the rows are numbered in order, and no two rows give the same product |
| A-C1 | each representative is the product of the declared logical rows it names times checks of the code, with its sign |
| A-C2 | the weight of a representative is at most `weight` |
| A-C3 | the representatives measured together on one block have pairwise disjoint supports; the products then commute |
| A-T1 | one cat for each block, one block or two different ones; every factor is a logical row of a named block and has no record selector |
| A-T2 | the part of a product on a block is a row of that block's declaration, when its logical qubits are literal |
| A-T3 | the ancilla band and the outcome band have the widths above |
| A-T4 | `stitch=K` is written exactly when a product is on both blocks |
| A-T5 | the stitch bit of a product is read later in the sequence by the frame update of the product's part on the first block |
| A-F1 | a run-time frame names factors on one data block, none under a selector, no logical qubit twice |

What depends on the parameter point, such as a symbolic logical qubit, is checked by the staged compiler,
which runs the same checks on every case and refuses a case without a declared row
(`gives no representative`).

### Physical cycles

`Sysc_cat_measure.cycle` writes one cycle of one product as existing system operations:

1. prepare the cat state with layers of CNOT gates,
2. run `verify` rounds that read the parities of its links,
3. move the cat to fresh qubits and read the old ones in X,
4. for a product on two blocks, stitch the two cats by `K` Bell pairs,
5. couple each cat qubit to one site of the representative,
6. read the cat in X.

The syndrome round of each block stands between two couplings. A cat state is as wide as its representative. A
part with several possible representatives takes the widest of them.

The number of cycles is fixed. A rejected cat state is not prepared again, and its bits are decoded with the
others. The architecture's own rule stops when one outcome leads by a margin, so that its number of cycles is
random. The compiler does not implement that rule. A paper's mean duration can enter only as a
[premise](PREMISE_LAYER.md).

## Lowering

`prepare_qec --opt cat-measure` writes every logical product measurement as a `catmeasure`, also those inside
fused gates (`Cat_measure_pass`). The representatives come from a catalog given with `--codes-from`, and the
output declares only the rows it uses. The number of cycles is the number of rounds of the code.
`FORMALRV_CAT_STITCH` sets the Bell pairs of a stitch, four by default.

A `catmeasure` names literal logical qubits, while a wire's logical qubit usually depends on an index. The
pass writes such a statement out as arms, each a loop of at most one trip:

| Wires of the product | Arms |
|---|---|
| one wire `e` plus numbers | one for each residue of `e` modulo the wires of a block |
| wires that move apart with a loop index, or are chosen by a condition | one for each trip of the loops around it, when their bounds are numbers and they have at most 64 trips |
| independent wires | one for each combination of their residues, at most 64 |

The pass refuses, with the message `cat-measure: ...`, a factor under a record selector, a code without a
`cat` declaration, a product without a declared representative (`gives no representative of`), and a product
on too many blocks (`is on 3 blocks`, when no relay applies).

## Lanes and relays

**Lanes.** In a layout file a family may hold fewer wires in a block than the code has logical qubits, and
families may share blocks:

```text
NAME CODE d=D wires=[LO, HI) [per=N] [lane=L slot=S]
```

Wire `LO + j·N + r` of a family in lane `L` is logical qubit `S + r` of block `j` of `L`. The program's
registers can so be interleaved bit by bit. Logical qubits of a block that no family holds are its *holes*
(`Code_layout.holes`). Two families of a lane on the same logical qubits are refused (`share logical qubits`).

**Relays.** A product on two data blocks and a third block, such as the port of a magic state, is measured
through a hole. The single factor of one data block is copied into a hole `h` of the other one. The product is
measured with `h` in its place, and `h` is measured out:

| Factor | Hole | Statements |
|---|---|---|
| `X_a` | the block's first hole, at rest in `\|0>` | `X_a X_h` (the copy), frame `Z_h` on its outcome; the product with `X_h`; `Z_h`, frames `X_a` and `X_h` on its outcome |
| `Z_a` | the second hole, prepared each time | `X_h`, frame `Z_h` (to `\|+>`); `Z_a Z_h`, frame `X_h`; the product with `Z_h`; `X_h`, frames `Z_a` and `Z_h` |

An X factor is preferred, because its hole needs no preparation.

## Run-time block frames

In the Walking Cat architecture a Clifford gate inside a block is not executed. The controller keeps a
Clifford frame for each block and measures later products as the frame conjugates them. Two statements express
this:

| Statement | Meaning | In the `.sysprog` |
|---|---|---|
| `frame clifford on F[b] [-]P` | the quarter rotation `exp(-i pi/4 P)` on logical qubits of one block, composed into the block's frame and not executed; with `-` the opposite sign | the premise `clifford_frame`: one operation that holds the block for the declared latency |
| `catmeasure ... via frame` | the products measured as the frames conjugate them, the representative chosen at run time | the cycle above, with every cat as wide as the declared `weight` |

`prepare_qec --opt block-frames`, with a layout and `cat-measure`, writes them
(`Lower_fuse.match_block_frame`). A quarter rotation through a `|Y+>` port whose data factors are on one block
becomes a `frame clifford`. If it stood under a record guard, the frame does too. A quarter rotation on two
blocks is still measured.

The staged compiler lowers a `frame clifford` only with `--opt premise=clifford_frame` and a declaration
`spec premise.clifford_frame` in the machine file, and refuses it otherwise. A verdict on such a listing is
conditional on that premise. The premise also covers that every conjugated product has a representative within
the declared weight. Without `block-frames` the same program compiles with every Clifford gate measured and no
premise.

## How it is checked

The certificate, the pass and the expansion are OCaml code checked by tests. No Lean theorem covers them.

- `compiler/test/qec_to_sys/cat_measure.ml`: the reader and the printer, each refusal of admission, the staged compile,
  and a state-vector simulation of the physical cycle on one block and on two. The parity of the value bits is
  an eigenvalue of the representative, the data are left in its eigenspace, and the flip of a stitch is the
  one stated.
- `compiler/test/qec_to_sys/cat_measure_pass_tests.ml`: the lowering, lanes, relays and block frames. On `[[6, 4, 2]]` blocks
  the lowered statements, taken as ideal measurements, act as the source on random states and on every path of
  outcomes that is drawn. A version without the copy's frame update, or with the sign of a Clifford frame
  reversed, fails.
- `compiler/analysis/ionq_codes`: the codes and the catalog of the IonQ audit, `IonQCodes.codes`. A search
  finds a representative of weight at most 30 for every product of at most three logical qubits of the memory
  code, and the certificate checks each.
- [Validation](../../FormalRV/Audit/IonQ/Resource/Reports/Validation.md): VM verdicts of single measurements
  on the memory code.

## Not done

1. Products on four blocks or more, and products on three blocks without an X or Z factor that a hole can
   take. The lowering refuses them by name.
2. Several products in one statement from the lowering. It writes one product for each statement, because the
   catalog has one representative of a product and not families of disjoint ones. The scheduler overlaps
   statements on different blocks.
3. A magic state held in several logical qubits of one block. Each port of a `|CCZ>` state is logical qubit 0
   of a fresh block of the ancilla code.
4. Representatives of products of more than three logical qubits of the memory code.
5. A Lean form of the statement. The Lean export refuses it.
6. The syndrome cycle and the transport steps of the architecture. The round is the generic one of the staged
   compiler with one `route`.
7. Clearing a block's frame by a logical teleportation, the inside of a `|CCZ>` factory (a contract), loss and
   leakage.
