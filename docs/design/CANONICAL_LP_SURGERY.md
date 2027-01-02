# Canonical lifted-product codes and thickened hypergraph surgery

[Documentation guide](../README.md) · [QPPM to QEC passes](QPPM_TO_QEC_PASSES.md) ·
[QEC to System passes](QEC_TO_SYS_PASSES.md)

The compiler implements two constructions of Zheng, Zheng, Jiang and Xu, "Logical computation with canonical
lifted product codes" (arXiv:2607.28605v2, cited below as the paper). The first is a logical basis of a
lifted-product code in which every logical qubit has one qubit of its own. The second is thickened hypergraph
surgery: one window of syndrome rounds that measures many logically disjoint Pauli products of a block in
parallel. Without them each product is a merge of its own, one after another. Two construction studies use
both: [`CainXuFixedSmallerCode`](../../FormalRV/Audit/CainXuFixedSmallerCode/README.md) and
[`CainXuFixedFixCode`](../../FormalRV/Audit/CainXuFixedFixCode/README.md).

## Parts

| Part | Module | Tool | Tests in `compiler/test` |
|---|---|---|---|
| The code of a seed, its canonical and residual logical pairs, its declaration | `Lp_canonical` (`compiler/lib/inputs`) | `lp_canonical.exe report`, `emit`, `relate` | `lp_canonical.ml` |
| A window on one block, and over several blocks | `Lp_block_window.build`; `Lp_port_window.build`, `build_star` (`compiler/lib/qppm_to_qec/surgery/merged`) | `lp_surgery.exe window`, `star` | `lp_surgery.ml` |
| The fault-distance obligations of a window | `Lp_surgery.certify` | `lp_surgery.exe certify FILE.qec --systems` | `lp_surgery.ml` |
| The extractor of a block | `Lp_extractor` | `lp_surgery.exe extractor` | `lp_extractor.ml` |
| The windows of a program | `Surgery_windows_pass` | `prepare_qec.exe --opt surgery-windows --opt lp-windows` | `lp_windows.ml`, `lp_window_orders.ml`, `lp_window_unions.ml` |
| The comparison of a stage with windows and its serial stage | `Qec_window_trace` | `window_trace.exe SERIAL.qec WINDOWED.qec` | `window_trace_cases.ml`, and each test of the row above |
| A product of high weight through the extractor | `Sysc_expand`, `Sysc_templates` | `qec_sys_staged.exe --opt extractors --opt layered-windows` | `extractor_merge.ml` |

Nothing of this acts on a program unless an option names it.

## The canonical basis

A seed is an `m × n` matrix `A` over `R = F2[x]/(x^l + 1)`. The code `LP_l(A, A†)` has `n²l` left qubits
`q_L(a, b, t)`, `m²l` right qubits, X checks `(c, b, s)` and Z checks `(a, e, s)`. Every index is a fiber
times `l` plus a position. `liftedProduct` in `FormalRV/QEC/FrontendAlgebraic.lean` lays the circulant of
`x^e` as the shift by `-e`. Its code on `A` is therefore this module's code on the entrywise conjugate of `A`.
`lean_seed` conjugates the seeds of `FormalRV/QEC/Instances.lean`, and `lp_canonical relate` compares two
declarations.

**Criterion.** A choice of `m` pivot columns `P` is admissible when `rank B(A[:, P]) = rank B(A)`, with `B`
the binary matrix of a matrix over `R`. The binary coordinates of the other `r = n - m` columns then lie in an
information set of `ker B(A)`. This form of the paper's criterion needs no assumption on `l`.
`Lp_canonical.admissible` lists every admissible choice. `Lp_canonical.canonical` takes the one that is named,
or the one whose heaviest codeword is lightest.

**Pairs.** For information columns `i, j` and a position `t`, `Zbar(i, j, t) = x^t u_i ⊗ e_j` lies on column
`j` of the left block and `Xbar(i, j, t) = x^t e_i ⊗ u_j` on row `i`. Here `u_i` is the codeword that is 1 at
column `i` and solves the pivot block at the pivot columns. The two rows meet on the one qubit `q_L(i, j, t)`,
the *information qubit* of the label. The label is `r² t + (r i + j)`, so a grid cell is one orbit of the
shift, as the `symmetry` declaration states.

**Residual pairs.** When the pivot block is not invertible the code has more than `r² l` logical qubits. The
other pairs are completed by elimination over F2 so that they commute with every canonical row. The codewords
on the pivot columns alone are declared rows, because a window on a whole column measures them beside its
products and must be able to name them.

**What is trusted.** Nothing of the construction. The result is an ordinary code block, and `Code.check_wf`
checks commutation, the rank and the symplectic pairing of the declared rows as for any declared code. The
distance field of the declaration is an input. This module establishes no distance.

## A window on one block

`Lp_block_window.build` reads the declared code only. A product is a list of X or Z logicals on distinct labels,
and no label is in two products.

- **Vertices.** All qubits of the columns (for Z) or rows (for X) that carry a measured logical row, except
  the information qubits of the labels that are not measured there.
- **Core hyperedges.** One for each check that anticommutes with a vertex's letter, attached to that check.
- **Augmentation edges.** For a product of several labels, edges of weight 2 between the information vertices
  of consecutive labels, each in `copies` parallel copies.
- **Thickening.** `layers` copies of the vertices and edges, a vertical qubit between consecutive copies of a
  vertex, a face for each edge and pair of consecutive layers, and a cycle for each pair of neighboring
  parallel copies. Layer 0 carries the data sites and deforms the checks of the code.

The result is a `part` declaration. The steps are modules of their own: the products and their labels
(`Measured_products`), the vertices (`Measured_vertices`), the skeleton (`Code_skeleton`), its layers
(`Thickened_ancilla`) and the frame rows (`Block_frame_rows`). A new check carries its data letter and X on its ancilla, a deformed check
carries Z on its edge qubit, and a `flux` row is Z on a face or a cycle, on ancilla alone. The generator
refuses a Y factor, a label outside the code, a label in two products, and a set of supports with a codeword
that is neither a product nor a declared row.

`test/qppm_to_qec/lp_surgery_tests.ml` compares windows on the code `[[468, 36, 20]]` (seed `C36`) with the paper's table, at
four layers and five parallel copies:

| Products | Vertex checks | Ancilla qubits | Flux checks |
|---|---:|---:|---:|
| 36 single-body Z | 432 | 612 | 216 |
| 18 ZZ pairs | 432 | 972 | 774 |
| 18 XZ pairs | 720 | 1476 | 990 |

## A window over several blocks

`Lp_port_window.build_star` measures, for each `j`, a factor on a data block times a factor on port block `j`.
Each block is a slot with a thickened part for its factor alone. The two information vertices of a product are
joined in every layer by `copies` parallel bridge qubits. The vertical qubits of those two vertices are bridge
qubits too, so that every check of a round stays in one slot. The faces and cycles that hold a bridge qubit
are rows of the `system`:

```text
flux[s] s.a[k].. bridge[b]..      Z on the named part ancilla of slot s and on the named bridge qubits
```

**Residual rows.** On a code with residual pairs the window of a slot also measures the declared residual rows
on its column or row. They are codewords of the punctured classical code, so no choice of vertices avoids
them. The system lists each as a product of its slot alone, with an outcome bit of its own. A program is
unchanged by these measurements only if none of its wires sits on a residual label, which
[the pass](#the-pass) checks.

**One part for the ports.** The part of a port depends only on the port's code, its factor and the thickening,
so all windows share one declaration. `build_ports` also puts the factors of several products on one port
block.

## The extractor

`Lp_extractor.build` is the paper's canonical extractor (Definition lp-column-canonical-extractor and, for X
products, Lemma LP-extractor-symmetric-case). It is one fixed ancilla graph for a block. It measures any
product of the canonical logicals of one letter, because its connections to the data are masked by the
product.

- **Lines.** The canonical X rows lie on rows of the left block and the Z rows on columns. A line is a row or
  column that holds some of them.
- **Vertices.** One for each fiber and position, the same vertex on every line.
- **Edges.** Each check of the other letter that meets a line is broken into cyclically adjacent pairs of its
  qubits, so that the check closes into a cycle.
- **Flux rows.** The cycles of the checks, then whole orbits of cycles under the shift until the cycle space
  is spanned.
- **Masking.** For a set `S` of labels, a data site is connected when an odd number of the labels in `S` hold
  it. Edge `j` of a check is connected when an odd number of the first `j + 1` of its qubits are connected.
  Both are parities of the selection bits.

The product of the vertex checks is the product of the selected logicals. The graph is connected, so nothing
else is measured.

**Readout.** The edges are read in Z at the end. The conjugate row of a logical anticommutes with the vertex
check of every connected site it meets. It is carried through the merge with Z on a path of edges, so after
the readout it is off by the parity of that path. The correction is the logical's own row of the product's
letter, once for each such site, under the guard of the site and that parity (`Lp_extractor.conjugate_sites`).

**Several blocks.** Each block has a copy of the graph, and a bridge qubit joins one vertex of a block to one
vertex of the next. The staged compiler uses this for a family merge selected by a table entry, such as the
write of a lookup (`--opt extractors` with `layered-windows`).

**Certificate.** `Lp_extractor.certify` reads the rows alone. It checks that the flux rows are cycles of full
rank on a connected graph. At no label, at every label and at each single label it checks that the connected
sites are the support of the product and that every check of the code commutes with every vertex check. The
rows are parities of the mask, so this covers every mask. The staged compiler also simulates the round units
and the merge as they are written.

**Differences from the paper**, on `[[468, 36, 20]]`:

| | The paper | Here |
|---|---|---|
| Connected edges of a check | the lighter of its two path matchings, at most 2 of 5 | the matching from its first qubit, up to 4. The lighter one is not a parity of the mask, and the classical operations of a listing are parities |
| Flux rows | 324 in nine orbits, not listed | 360 in ten orbits |
| Soundness boosting (Step 3) | edges added until the graph is certified sound; none listed for this code | not done; a graph that is not connected is refused |
| Y products, both letters in one product | the asymmetric case with bridged edges | not implemented: one letter a product |

## A window whose products are under selectors

A fix-up of a Toffoli is measured or not according to an outcome of the same layer, while a window measures
the set of products it was built for. The compiler builds the window for every product and leaves a product
out by not measuring some of its rows. The paper does not describe this case.

**Switch rows.** The switch rows of a product are the new checks that anticommute with a declared X or Z row
of one of its labels. For a Z factor this is the vertex check at the label's information qubit. For a two-body
product it is also the vertex check at the information qubit of its port.

**Why leaving them out is right.** Every other row of the window commutes with both declared rows of the
product's labels, so those logical qubits are untouched. The rows that remain are those of the paper's window
for the other products, with ancilla that stays in its initial state. The outcomes of the other products are
read from the same checks as before, and the frame rows still commute with every check.

**What is checked.** `Qec_surgery_certificate.check_switch` (condition A-T7) refuses a selected product when

- its factors carry different selectors,
- it has no switch row,
- the outcome of another product is read from one of its switch rows, or
- a bridge qubit on one of its switch rows is also on another row.

The staged compiler puts the preparation of the check qubit of each switch row under the selector, and
simulates the round unit at sampled values of the selectors. A selector is one record bit or one cell of the
source register. Window options: `masked-fixups`, `shared-ports`, `trip-outcomes`.

## What the certificate checks

`Qec_surgery_certificate` checks the ideal circuit of a window and does not trust the generator. On `flux`
rows:

| Condition | Content |
|---|---|
| A-S1 | a flux row of a part names distinct ancilla of the part; one of a system names ancilla of its own slot and existing bridges |
| A-S2 | a flux row meets the ancilla and bridge qubits of every new check of every slot evenly |
| A-S3 to A-S6 | no further condition: a flux row is Z on qubits prepared in `|0>` and commutes with every row, so it adds nothing to what the window measures |
| A-T3 | the rows of a round include the flux rows |
| A-T6 | the slots of a statement are bound to different blocks; blocks of one family must be a nonzero literal apart, also in a loop over a run of blocks |

## Fault-distance obligations

`Lp_surgery.certify` computes each obligation from the declared part and code. For a window over several
blocks it reads the joint part (`Lp_surgery.joint`): the blocks side by side, the bridges as ancilla.

| Obligation | How it is decided |
|---|---|
| Elementary connectivity | one new check per data qubit, one deformation per edge qubit and per check |
| A length-`m` thickening of the layer-0 skeleton | the layers are recovered from the vertical qubits; every edge has its copy and its face in each layer |
| Core hyperedges are the anticommuting checks | recomputed from the checks of the code |
| Augmentation edges of weight 2 on information vertices, with their cycles | the information vertex is the qubit where the declared X and Z rows of a label meet |
| The skeleton is the punctured classical code | the declared checks are those of the seed; the other vertices lie on pivot fibers |
| No logical operator on the ancilla | the symplectic rank of the merged rows: the merged code keeps `k` minus the number of measured operators |
| The numeric hypotheses of the paper's theorem | `m >= gamma_A` and `m t >= d` when the pivot block is invertible; `2 m >= d` for a monomial seed |

Here `m` is the number of layers, `t` the number of copies, `d` the assumed distance of the code and `gamma_A`
the largest column weight of the inverse of the pivot block.

**Why the skeleton is sound.** Suppose the syndrome of a vertex vector `y` has weight below `t`. Then every
augmentation pair is satisfied, since a violated pair costs `t`. The information part of `y` is that of a sum
`h` of products, and `y + h` is supported on pivot vertices. There its weight is at most `gamma_A` times the
weight of its syndrome. So the skeleton is `(t, 1/gamma_A)`-sound, which is the hypothesis of the theorem.

**What is cited and not proved.** The paper's Theorem formal-surgery-distance-preserving, which says that
these hypotheses give a merged code of dressed distance at least `d`, and the theorem of Williamson and Yoder
that `d` rounds before, during and after the merge then give a phenomenological fault distance of at least
`d`. The distance of the data code is an input too.

**What is searched on a small code.** `test/qppm_to_qec/lp_surgery_tests.ml` looks at every operator of weight below 4 on merged
codes of the toy code `[[100, 26, 4]]`. A window of two layers has no logical operator among them. The same
window without thickening has one.

The layers and copies serve the fault distance only. A window of one layer and one copy, the default of the
pass, measures the same products, and the surgery certificate, the simulation of the round units and the VM do
not depend on them. `FORMALRV_LP_LAYERS` and `FORMALRV_LP_COPIES` set them for `lp-windows`.

## The pass

With `--opt surgery-windows --opt lp-windows` the window pass measures the independent products of a loop
block by block. The trips that fall in one data block are one window, whatever their labels. A product with a
port block gets a window over several blocks.

Conditions:

- A unit gets windows only when each of its operands and loop bounds is a literal once its loops are written
  out, with `rv_database` read as 0 (`Window_units.formal_operand`). The comparison with the serial
  stage refuses any other unit, so a window there could not be checked.
- A window that also measures residual rows is built only when no statement of the file names a residual label
  (`Window_shapes.residual_idle`). `prepare_qec --wires-per-block N` gives such a layout: a data block
  holds `N` wires, on its labels `0 .. N - 1`. Otherwise the window is refused with the label that was found.

**Runs of blocks.** With `--opt window-runs`, windows that repeat block after block with shifted trips and
ports are written as one loop over the blocks. From `test/qec_to_sys/lp_windows.ml`, inside `for 0 <= rv_run_k < 3:`

```text
.. = surgery ALL k from 0 to 4 . Z[LogicData[rv_run_k][k]] Z[LogicalAncilla[k*3 + rv_run_k*12 + ..
```

The outcome bits of a run lie side by side in trip order, so a loop that reads them is cut only at the ends of
the run. The copies act on different blocks, ports and bands, so they are the same windows one after another.

## The windowed stage against the serial stage

The certificate says that a window measures the products its statement lists. It does not say that these are
the products of the loop the window replaced, nor that a later statement reads the bit it read before.
`window_trace.exe SERIAL.qec WINDOWED.qec` checks that. The serial stage is the same source lowered with the
same options less the window options.

Each gadget that holds a window is expanded in both stages to a list of logical operations: measurements of
Pauli products, preparations, magic states, frame updates and stores into a source record. An operation acts
on resources: a logical qubit of a data block or of a fresh ancilla block, a measurement outcome, a cell of a
source record. Operations that share no resource commute. Operations that act by one and the same Pauli letter
on every resource they share commute too. So for each resource the check compares the sequence of *runs*,
where a run is a maximal sequence of operations with one letter on that resource. Two stages are the same
program when they have the same runs in the same order on every resource, each with the same operations in any
order.

Fresh ancilla blocks and outcomes have different names in the two stages. The check renames them by how they
are created and what they meet. A wrong renaming can only make the check fail: equal runs under names that are
unique in each stage give a renaming that carries one stage to the other.

A gadget is refused when

- two products of a window act on one operand,
- an operation other than a product of a window acts on a residual label,
- the calls of the two stages differ in name or in an argument other than the frame bases,
- a statement is of a kind the check does not model, or
- an operand, a loop bound or a record band is not resolved after expansion.

The check says nothing about a gadget without a window, which the pass leaves as it was apart from larger
frames. That the physical rounds measure the products is the task of the surgery certificate and of the staged
compiler's simulation of the round units.

## The whole program

The program of `CainXuFixedSmallerCode`, modular exponentiation for 2,048 bits on `[[468, 36, 20]]`, is
compiled to a timed listing with windows. Each option below removes one cause that keeps independent
operations apart or makes the program too large. Every option is off by default. Those of the middle column
act in `prepare_qec`, those of the staged compiler in `qec_sys_staged`. The two pass references describe each
of them.

| Cause | Stage | Option |
|---|---|---|
| One window statement for each data block | `prepare_qec` | `window-runs` |
| The levels of a copy tree or of a phase grid have operands at powers of 2, so their loops get no window | `prepare_qec` | `unroll-levels` |
| The trips of a loop share an operand (the word of a table write, a shared control) | `prepare_qec` | `commuting-groups`; `source-stores` when each trip stores an outcome in a cell of its own |
| The two ancillas of a fix-up lie side by side, and the scheduler compares the blocks of a loop as a range | `prepare_qec` | `port-lanes`, `trip-bodies` |
| The windows of a fix-up follow the frame updates of the fix-up before it | `prepare_qec` | `data-first` |
| The base of the data register is a formal, so the scheduler does not know the blocks of a frame update | `prepare_qec` | `literal-base`, `literal-families` |
| A layer holds the blocks of all its Toffolis from its start to its end | `prepare_qec` | `magic-chunks`, with `late-prep`, `late-holders` and `prompt-releases` of the staged compiler |
| A fix-up measures its products whatever the outcome | `prepare_qec` | `masked-fixups`, `shared-ports`, `trip-outcomes` |
| Two levels of a carry tree meet in one block and follow one another | `prepare_qec` | `interleave-carry`, `pair-levels`, `joint-windows` |
| A product of high weight touches the bits of a word one after another | staged compiler | `extractors`; `cat-labels` measures it through a cat state, which is not fault tolerant |
| A helper for frame updates has a symbolic record width, so each call of it is a barrier | staged compiler | `frame-widths`, with `call-windows` |
| A span or a step of a loop reads a table of the program's input | staged compiler | `bit-slots` |
| A record parity over a run of syndrome bits is read as every record of its form | staged compiler | `parity-hulls` |

Two limits of the schedule remain. The scheduler and the VM compare the blocks of a loop as a range. The three
blocks of a `|CCZ>` state are consecutive, so the ports of the three window groups of a Toffoli layer
alternate and the groups run one after another. And a call is placed with its peak demand of factories over
its whole span, so two layers overlap only when the states of both fit the factories of the machine.

The figures of the study, what the compiler and the VM checked and what they did not finish are in [its
account](../../FormalRV/Audit/CainXuFixedSmallerCode/Resource/Surgery/README.md).

## Limits

- Not claimed: the circuit-level fault distance (the order of the gates of a check, hook errors), a decoder, a
  threshold, or atom loss.
- Not implemented: a Y factor in a window (the paper's Lemma hypergraph-intertwining-one-way), the
  inter-column gadget (Definition main-LP-intercolumn-surgery) and the magic-state injection built on it, and
  the paper's seed gadgets.
- Each block of a `|CCZ>` state holds one logical qubit, also on a code with `k > 1`.
- A selected product is supported only in a window without thickening, with one selector for all its factors.
- The extractor and the bridges between its copies are not thickened against measurement errors.
- The certificate, the obligations and the comparison are OCaml programs checked by tests. No Lean theorem
  states that they are correct.
