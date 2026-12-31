# Covering blocks: a heavy logical operator reached by a transversal gate

[Documentation guide](../README.md) · [Transversal gates](TRANSVERSAL_GATES.md) ·
[Multiple-code layout](MULTICODE_LAYOUT.md) · [Cat-state measurement](CAT_STATE_BLOCKS_PROPOSAL.md) ·
[Alice & Bob audit](../../FormalRV/Audit/AliceBob/README.md)

In some codes one of the two logical operators of a qubit is light and the other is heavy. The LDPC-cat
architecture of the Alice & Bob audit (arXiv:2610.37839) keeps its data qubits in one block
`[[5045, 1434, 16]]`, where a logical Z has weight 1 and a logical X has weight 16 or 17. (The audit exchanges
the letters X and Z of the paper.) A heavy operator is reached through a second code block, the *cover*, laid
over its support:

1. prepare the covering qubits in `|+>`,
2. apply one layer of CNOT gates, from each covering qubit onto the data qubit it faces,
3. run syndrome rounds of the block and of the cover,
4. read every covering qubit in X; the parity of the outcomes is the value of the logical X.

A canonical merge measures the same operator through one check qubit that touches the whole row, so a fault on
that qubit reaches many data qubits. A covering qubit is coupled to one data qubit only.

The `.qec` language has a statement for the coupling layer (A) and a family for the covering block (B). The
compiler writes them under the options `cover-gates` (C) and `cover-fanout` (D), and `cover-overlap` (E)
checks a restriction of the chip.

## A. The statement

```text
transversal CX F[e] X[G[b][j1]] X[G[b][j2]] ..     the block F[e] is the control
transversal CX Z[G[b][j1]] Z[G[b][j2]] .. F[e]     the block F[e] is the target
```

`F[e]` is the cover, a block of a code with one logical qubit. The factors are distinct logical rows of one
letter of one block `G[b]` of another declared code.

**Physical layer.** Let `s_0 < s_1 < ..` be the support of the product of the rows. The layer is one CNOT for
each `s_i`: from covering qubit `i` onto data qubit `s_i` for an X product, the other way for a Z product. It
reads and writes no record.

**Logical action.** The CX from the cover's logical qubit onto every listed logical qubit, or from every
listed one onto the cover's.

**Certificate.** `Sysc_transversal.realise_cover` checks the pairing by conjugating stabilizers and logical
rows:

| Condition | Content |
|---|---|
| T1 | the cover's code has one logical qubit and at least as many qubits as the support; the rows are positive, of one letter and distinct |
| T2 | the layer maps every check of the two blocks into the group that their checks generate, sign included |
| T3 | it maps every declared logical row of the two blocks onto its image under the logical action, times an element of that group |

A chain with links `Z_i Z_(i+1)` passes on every product of X rows of a CSS code with positive rows: a Z check
meets the support in an even number of qubits, and an even Z string on a chain is a product of its links. A
cover may be longer than the support. Its other qubits are then in no pair, so rows of different weights can
use one covering code.

**Rounds.** The statement holds none. The lowering writes them after it, on the cover and on the block, with
the number of rounds of the covered block.

**Example.** From `compiler/test/qec_admission/cover_gates.ml`, a toy block `[[11, 6, 2]]` with `logX[0] = X[0]X[7]X[9]`.
With a cover of three qubits, `transversal CX LogicalAncilla[0] X[Data[0][0]]` is the layer
`CNOT cover[0], data[0]`, `CNOT cover[1], data[7]`, `CNOT cover[2], data[9]`. For the product of rows 0 and 4,
`X[0]X[2]X[9]X[10]`, data qubit 7 is in both rows and in no pair.

## B. Fresh blocks of a declared code

A cover has the length of its row, so a file needs fresh blocks of more than one code. `LogicalAncilla@CODE`
is a family of fresh blocks of the declared code `CODE`:

```text
alloc LogicalAncilla@Chain17Zd16[s,s+1)
prepare |+> -> LogicalAncilla@Chain17Zd16[s,s+1)
```

`LogicalAncilla` alone is the family of the file's ancilla code. The blocks of every `LogicalAncilla@CODE` are
numbered in the frame of `LogicalAncilla`, so an index names one block of one code and the program header has
no entry for the family. In the listing a covering block is requested as plain ancilla qubits. Its rounds are
the extractions that the program writes, and no background maintenance covers it.

## C. Lowering

The option `cover-gates` of `prepare_qec` uses the file's ancilla code as cover when that code has the right
width and passes the certificate. Otherwise, under a layout (`--layout`), it declares a chain in the file:
`Chain<m>Z`, or `Chain<m>Zd<d>` when the distance `d` of the covered block is below `m`. The distance is that
of the block, so that a product with the chain runs the rounds of the block.

| Operation of the source | Statements |
|---|---|
| a product of logical X rows is measured, the qubits are kept | cover in `\|+>`; `transversal CX` onto the rows; rounds of both blocks; X readout of the cover |
| a CNOT, or two CNOTs from one control, onto rows of the block | the same cover, joined to the control by the merge `Z[cover] Z[control]` during its rounds, then read in X; two frame updates |
| an X readout that returns its qubit to `\|0>`, with `reset-read` | the measurement above, a Z measurement and an X frame update |

A product of logical Z rows has weight one a factor and stays a canonical merge.

A row that is a loop variable or depends on a call argument is not a number in its unit. For one such row the
staged compiler calls a helper `coverLayer<K>__<Code>` with one alternative for each row. Several rows of
which one is not a number are lowered by surgery.

`Expand_states.expand_cover` writes the layer as CNOT gates with a `route` before them. The VM has no rule of
its own for a cover.

## D. A row that a table word selects

A lookup writes a table word onto a register: the targets of its CX are the bits that the word sets. The
family form lays one cover over the union of the rows:

```text
transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j]]
```

Covering qubit `i` is paired with the `i`-th qubit of the union of the supports, whatever the masks. The CNOT
of a pair runs when an odd number of the rows with mask 1 hold its data qubit. The rows are X rows. The
bounds, the block and every row are numbers in the unit, no row is named twice, and the mask is a 0/1
parameter expression.

`Sysc_transversal.realise_cover_union` certifies each row alone, through its own pairs. Every selection is
then right: its layer is the product of the layers of its rows, a pair that two rows share cancels, and the
claimed images multiply in the same way. One certificate serves all table words.

The option `cover-fanout`, with `cover-gates`, writes this form for a loop `for v: if mask(v): CX(c, t(v))`
whose targets are numbered rows of one block. In the listing each CNOT is an arm of a `case` on the parity of
the masks. With `pack-loops` and `case-windows` the cases run at the same time.

## E. The overlap rule

On the LDPC-cat chip one fixed qubit faces each data qubit. Two covers that face the same data qubit therefore
need the same qubit and must not be alive at once. This is a property of the machine, not of the statement:
the listing gives each cover ancilla qubits of its own, and the VM only keeps two gates on one data qubit
apart.

The option `cover-overlap` of `qec_sys_staged` (`Sysc_cover_overlap`) checks the rule on the compiler's
schedule. It changes no unit. It refuses the compile when two covers that may face one qubit can be alive at
once.

- The support of a cover is every data qubit that a two-qubit gate couples to it. For a family this is every
  pair, whatever the masks. For a row that is not a number it is every row of the code.
- A cover is alive from its request to the end of its readout, or to its release when not all of its qubits
  are read in the same sequence.
- Covers of two trips of a loop are compared one period apart. The covers of a called gadget are placed at the
  call. The alternatives of a `case` exclude each other.

It also refuses what it cannot decide: times that the provers do not order, supports that are not shown apart,
the trips of a loop with a declared step, a recursive unit with a cover, a cover that is a stored block or is
handed to another gadget, and a cover whose request and release are in different sequences.

An acceptance assumes that the printed schedule is the one that runs, and that the precondition of a unit
holds at its calls. A listing that is compiled without the option or edited afterwards is not checked.

In the basic schedule a request is placed at the start of its segment, so two covers written one after the
other can overlap by the readout of the first. `late-items` places each request at the first use of the cover.

## 11. Options of a listing with covering blocks

| Stage | Options | Effect |
|---|---|---|
| `prepare_qec` | `read-frames`, `reset-read`, `reset-read-linear`, `fuse-cx-pair`, `fuse-cx`, `cover-gates` | the covering statements of C |
| | `cover-fanout` | the family form of D |
| | `transversal-cx` | a CNOT between two blocks of one code with one logical qubit is a transversal gate and needs no cover |
| | `clone-by-value`, `shape-copies`, `literal-choices`, `site-bounds` | wires that depend on call arguments get a literal place in the layout |
| `qec_sys_staged` | `cat-gates` | the listing may hold only CNOT gates, Hadamards on fresh qubits, and X and Z readouts, the operations of a cat qubit |
| | `pack-loops`, `case-windows` | the rounds of cover and block run together, and the gates of a family are one moment |
| | `min-arms` | the bound `min(a, b)` of a loop is not charged at its larger arm |
| | `late-items`, `cover-overlap` | the overlap rule of E |

`compiler/test/qec_to_sys/cover_overlap.ml` holds a complete list of staged options in this style. The recipe and the
results of the audit's program are in its [resource folder](../../FormalRV/Audit/AliceBob/Resource/README.md).

## Relation to the cat-state measurement

A cover in `|+>` that is held by its `ZZ` links is a cat state. A [`catmeasure`](CAT_STATE_BLOCKS_PROPOSAL.md)
couples a new cat state in every cycle, to a lighter representative that is declared, and votes over the
cycles. A cover is prepared once, coupled once to the declared rows, kept for the rounds of the block, and can
be a factor of a merge. This suits cat qubits, on which one kind of flip is suppressed.

## How it is checked

- `compiler/test/qec_admission/cover_gates.ml`: the certificates accept rows and products of the toy block, of a surface
  code and of `[[5045, 1434, 16]]`, and refuse wrong covers (a chain shorter than the support, a chain with
  links of the wrong letter, a cover with two logical qubits, a row that is named twice or not declared). The
  protocol runs on a stabilizer simulator with every logical qubit in a Bell pair with a reference qubit and
  symbolic outcomes, so that one run covers every branch. For D, every selection of the six rows of the toy
  block is run.
- `compiler/test/qec_to_sys/cover_lowering.ml`: small sources through `prepare_qec` and `qec_sys_staged`. Each encoded
  stage acts as the gates of its source, and does not when the frame updates of the lowering are removed.
- `compiler/test/qec_to_sys/cover_overlap.ml`: covers on disjoint rows alive together are accepted. Covers on rows that
  share a qubit are accepted one after the other and refused together.

## Limits

- No Lean theorem covers the certificates, the lowering or the overlap check. The Lean reader does not read a
  stage with a covering block.
- No fault distance and no decoder is claimed. The certificate concerns the ideal circuit.
- A cover lies on one block. It is a block of a declared code.
- A Hadamard on a qubit of the block that no readout follows still measures the row through one check qubit.
- In D a family whose rows are not numbers, or that is under record selectors, is lowered without the option.
- E does not tell two rows apart that are not numbers in their unit. Two such covers on one block are accepted
  only one after the other. The rule is applied to every covered block, also where a machine does not need it.
- Which qubit faces which on the chip, and any movement between them, is not modeled. The coupling uses the
  ordinary `route` call.
