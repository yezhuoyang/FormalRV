# Canonical lifted-product codes and thickened hypergraph surgery

[Documentation guide](../README.md) · [Code map](../codemap/README.md) · [QPPM to QEC passes](QPPM_TO_QEC_PASSES.md) · [QEC to System passes](QEC_TO_SYS_PASSES.md)

This note describes the compiler's implementation of two constructions of Zheng, Zheng, Jiang and Xu,
"Logical computation with canonical lifted product codes" (arXiv:2607.28605v2, cited below as the paper): the
canonical logical basis of a lifted-product code, and the parallel measurement of logically disjoint Pauli
products by thickened hypergraph surgery. Two construction studies use it:
[`CainXuFixedSmallerCode`](../../FormalRV/Audit/CainXuFixedSmallerCode/README.md) and
[`CainXuFixedFixCode`](../../FormalRV/Audit/CainXuFixedFixCode/README.md).

## What is implemented

| Piece | Module | Tool | Test |
|---|---|---|---|
| The code `LP_l(A, A†)` of a seed, the criterion for a canonical basis, the canonical pairs, the residual pairs, the declared block | `compiler/lib/inputs/lp_canonical.ml` | `bin/lp_canonical.exe report`, `emit`, `relate` | `test/lp_canonical.ml` |
| A window on one block: any logically disjoint set of X and Z products | `Lp_surgery.build` (`compiler/lib/qppm_to_qec/lp_surgery.ml`) | `bin/lp_surgery.exe window` | `test/lp_surgery.ml` |
| A window over several blocks: products of a label of one block with a label of another | `Lp_surgery.build_star` | `bin/lp_surgery.exe star` | `test/lp_surgery.ml` |
| The fault-distance obligations of a window | `Lp_surgery.certify` | both tools print them; `bin/lp_surgery.exe certify FILE.qec --systems` checks every window system of a lowered program | `test/lp_surgery.ml` |
| The windows of a program: `prepare_qec --opt surgery-windows --opt lp-windows` | `Surgery_windows_pass` (`shape_of`, `plan_loop`, `residual_idle`), `Surgery_windows.block_runs` | `bin/prepare_qec.exe` | `test/lp_windows.ml`; the studies' layer and adder runs |
| A layout that leaves a code's last labels unused: `prepare_qec --wires-per-block N` | `Rules1.wires_per_block`, `data_per_block` | `bin/prepare_qec.exe` | `test/lp_windows.ml` |
| The windows of a run of blocks as one loop: `--opt window-runs` | `Surgery_windows_pass.emit` | `bin/prepare_qec.exe` | `test/lp_windows.ml`; the whole program of `CainXuFixedSmallerCode` |
| The windowed stage against the serial stage: the same logical operations | `Qec_window_trace` (`compiler/lib/qec_admission/qec_window_trace.ml`) | `bin/window_trace.exe SERIAL.qec WINDOWED.qec` | `test/lp_windows.ml` |
| The level loops of a copy tree and the layers of a phase grid written out, so that the loops inside them get windows: `--opt unroll-levels` | `Surgery_windows_pass.unroll_levels`, `presence_interval` | `bin/prepare_qec.exe` | `test/lp_windows.ml`; the lookup cuts of `CainXuFixedSmallerCode` |
| A family merge's members without the data base: `--opt literal-families` | `Surgery_windows_pass.literal_families` | `bin/prepare_qec.exe` | `test/cat_labels.ml` |
| A product of many logicals of several blocks measured through a cat in one round's contact: `--opt cat-labels` of the staged compiler | `Sysc_expand.labelled_members`, `label_runs`, `expand_merge`; `Sysc_templates.check_contacts` | `bin/qec_sys_staged.exe` | `test/cat_labels.ml` |
| A loop whose trips share an operand cut into the loops of its commuting groups, so that the groups of independent trips are windows: `--opt commuting-groups` | `Surgery_windows_pass.commuting_segments`, `group_touches`, `touches_clash` | `bin/prepare_qec.exe` | `test/lp_windows.ml`; the lookup cut of `CainXuFixedSmallerCode` |
| The two ancillas of a fix-up in lanes, and a trip's measurements on its own ancillas as one loop body: `--opt port-lanes`, `--opt trip-bodies` | `Surgery_windows_pass.relocate_lanes`, `blockwise`, `off_data` | `bin/prepare_qec.exe` | `test/lp_windows.ml`; the Toffoli-layer cut of `CainXuFixedSmallerCode` |
| The groups of a trip in the order data, off the data, frame updates, each moving only past groups it commutes with in its trip: `--opt data-first` | `Surgery_windows_pass.data_first`, `group_effects`, `ordered_in_trip`, `group_class` | `bin/prepare_qec.exe` | `test/lp_windows.ml`; the Toffoli-layer and adder cuts of `CainXuFixedSmallerCode` |
| A loop that stores each trip's outcome in a source cell of its own, cut by `commuting-groups` as well: `--opt source-stores` | `Surgery_windows_pass.group_touches` | `bin/prepare_qec.exe` | `test/lp_windows.ml`; the unlookup cut of `CainXuFixedSmallerCode` |
| A frame helper of its record band's width, so that a gadget that updates frames is a packed call of its caller: `--opt frame-widths` of the staged compiler (with its `call-windows`) | `Sysc_expand.frame_widths`, `frame_helper`; `Sysc_listing.check_dispatch` | `bin/qec_sys_staged.exe` | `test/frame_widths.ml`; the adder cut of `CainXuFixedSmallerCode` |
| The canonical extractor of a block: the graph, the masked rows, what its readout corrects | `Lp_extractor.build`, `rows`, `certify`, `conjugate_sites` (`compiler/lib/qppm_to_qec/lp_extractor.ml`) | `bin/lp_surgery.exe extractor` | `test/lp_extractor.ml` |
| A product of many logicals of several blocks, selected by a table's entry, measured by the extractors of its blocks bridged in a chain: `--opt extractors` of the staged compiler | `Sysc_expand`, the section "the canonical extractor"; `Sysc_templates.check_extractor_unit`, `check_extractor_merge` | `bin/qec_sys_staged.exe` | `test/extractor_merge.ml`; the lookup cuts of `CainXuFixedSmallerCode` |
| The two levels of a trip of a carry tree as one gadget: `--opt pair-levels` | `Interleave_carry.pair_gadget`, `trip` | `bin/prepare_qec.exe` | `test/interleave_carry.ml` |
| Two loops of a unit side by side, their windows on one block one window: `--opt joint-windows` | `Surgery_windows_pass.twin_order`, `joint_one`, `joint_shape` | `bin/prepare_qec.exe` | `test/lp_windows.ml`; the adder cuts of `CainXuFixedSmallerCode` |
| A window whose products are each measured or left out by a record bit or a source cell; the fix-up of a Toffoli under the outcome that selects it, the release of a power product under its stored outcome; a product on one wire at every trip as a window a trip: `--opt masked-fixups` | `Surgery_windows_pass.spread_guard`, `masked_fixups`, `one_wire`, `a_trip`; `Qec_surgery_certificate.switch_rows`, `check_switch` (A-T7); `Sysc_expand.open_window`, `Sysc_templates.check_masked_window` | `bin/prepare_qec.exe`, `bin/qec_sys_staged.exe` | `test/lp_windows.ml`; the Toffoli-layer and unlookup cuts |
| A port block with the factors of several products; the ancillas of a layer's fix-ups as labels of shared blocks: `--opt shared-ports` | `Lp_surgery.build_ports`; `Surgery_windows_pass.hoist_ports`, `shared_one`, `shared_run`, `shared_readout` | `bin/prepare_qec.exe` | `test/lp_surgery.ml`, `test/lp_windows.ml`; the Toffoli-layer cut |
| A product group's outcome bits in trip order: `--opt trip-outcomes` | `Surgery_windows_pass.emit` | `bin/prepare_qec.exe` | `test/lp_windows.ml` |

Nothing changes unless `lp-windows`, `--wires-per-block` or one of the options of the rows after it is given or
a declaration holds a `flux` row. The `cat-labels` row is not surgery: a cat state stood in for the paper's
extractor until `extractors` ([the extractor](#the-extractor), [the whole program](#the-whole-program)).

## The canonical basis

A seed is an `m × n` matrix `A` over `R = F2[x]/(x^l + 1)`. `Lp_canonical` lays the code out as the paper does
(Eq. main-LP-parity-checks with `B = A†`): `n²l` left qubits `q_L(a, b, t)`, `m²l` right qubits, X checks
`(c, b, s)` and Z checks `(a, e, s)`, every index a fibre times `l` plus a position.
`FormalRV/QEC/FrontendAlgebraic.lean`'s `liftedProduct` lays the circulant of `x^e` as the shift by `-e`, so its
code on `A` is this module's code on the entrywise conjugate of `A`, qubit for qubit: the seeds taken from
`FormalRV/QEC/Instances.lean` are conjugated (`lean_seed`), and `lp_canonical relate` checks that the checks of
the two declarations are the same set.

**Criterion.** A choice of `m` pivot columns `P` is admissible when `rank B(A[:, P]) = rank B(A)`: the binary
coordinates of the other `r = n - m` columns then lie in an information set of `ker B(A)`. This is the paper's
criterion in the form that needs no assumption on `l` (Proposition main-LP-even-lifting-basis and the remark after
Theorem basis-canonical-product-code); for odd `l` it is Theorem formal-condition-canonical-LP. `admissible`
lists every admissible choice; `canonical` takes the named one or the one of least heaviest codeword.

**Pairs.** For information columns `i, j` and a position `t`: `Zbar(i, j, t) = x^t u_i ⊗ e_j` on column `j` of
the left block and `Xbar(i, j, t) = x^t e_i ⊗ u_j` on row `i`, with `u_i` the codeword that is 1 at column `i`
and `w_(i,p)` at pivot column `p` (`A' w_i = A[:, i]`). The two meet on the one qubit `q_L(i, j, t)`. Labels are
`r² t + (r i + j)`: one orbit of the shift per grid cell, which is the layout the `symmetry` declaration states.

**Residual pairs.** When `B(A')` is not invertible the code has `k > r² l` logical qubits. The rest are completed
by elimination over F2 so that every residual operator commutes with every canonical one. The codewords of the
classical code supported on the pivot columns alone are declared rows: on column `j` they are the Z rows of the
first residual pairs, on row `i` the X rows of the next ones. A window on a whole column measures them beside its
products, and can name them only because they are declared.

**What is trusted.** Nothing of the construction: `block` returns an ordinary `Code.block`, and
`Code.check_wf` checks commutation, the rank, and the symplectic pairing of the declared rows, as for any
declared code. The declaration's distance field is an input; this module establishes no distance.

## A window on one block

`Lp_surgery.build` reads only the declared code. For a set of products, each a list of X or Z logicals on
distinct canonical labels, no label twice:

- **Vertices.** A measured row of letter `L` lies in one column (Z) or row (X): the canonical rows of letter `L`
  that share qubits with it, transitively. The vertices are all the qubits of that column but the information
  qubits of the labels not measured there. This is the classical code punctured on unmeasured information
  coordinates only; a puncture of other coordinates lowers the rank of the incidence and leaves logical
  operators on the ancilla, which the obligations below detect.
- **Core hyperedges.** One per check that anticommutes with a vertex's letter, attached to that check.
- **Augmentation edges.** For a product of several labels, weight-2 edges between the information vertices of
  consecutive labels, each in `copies` parallel copies.
- **Thickening.** `layers` copies of the vertices and edges, a vertical qubit between a vertex's consecutive
  copies, a face per edge and pair of consecutive layers, a cycle per pair of neighbouring parallel copies in
  each layer (Definition length-m-thickening). Layer 0 carries the data sites and deforms the checks.

The result is a `part` in the form `Surgery_generator` writes: a new check carries its data letter and X on its
ancilla, a deformed check Z on its edge qubit. Faces and cycles are the one new row, `flux Z[a.k]..`, a check on
part ancilla alone. In the paper's letters the ancilla is Hadamard-conjugated: its vertex checks act by Z on the
edges and its cycle checks by X.

When the measured supports carry a codeword that is not a product (the pivot-only codewords of a seed whose
pivot block is not invertible), it must be a declared row; it is then listed among the part's `gives`, and
`built.extra` names it. A codeword that is neither is refused.

## A window over several blocks

`Lp_surgery.build_star` measures, for each `j`, a factor on a data block times a factor on port block `j`. Each
slot's part is its own thickened gadget for its factor alone. The two information vertices of a product are
joined in every layer by `copies` parallel bridge qubits. So that every row of a round stays in one slot, the
vertical qubits of those two vertices are bridge qubits too, and the faces and cycles that hold a bridge qubit
are rows of the `system`:

```text
flux[s] s.a[k].. bridge[b]..      Z on the named part ancilla of slot s and on the named bridge qubits
```

A face of a bridge and the cycles of its copies are rows of the port's slot; the faces of a slot's core edges
through its information vertex are rows of that slot. A bridge may now sit on a new check without a data site
when its part is thickened (its upper layers).

**Residual rows.** On a code with residual pairs every slot's own window also measures the declared residual
rows on its column or row (two per column of LP24). They cannot be left out: they are codewords of the punctured
classical code, so the product of the window's vertex checks on their support is that operator. The system lists
each as a product of its slot alone, after the bridged products (`star.sextra`), and the surgery statement names
it with an outcome bit of its own. A program is unchanged by these measurements only if no wire of it sits on a
residual label, which the pass checks on the stage it rewrites (below).

**One part for the ports.** A port's part depends on the port code, its factor and the thickening only. The pass
declares it under one name for every window with that port (`LpPortZ0LP36_1x1`: Z on label 0 of an `LP36` block,
one layer, one copy), so a file holds it once, the certificate checks it once and the staged compiler writes one
round unit for the ports of every window. `append_declarations` refuses two different parts of one name.

## The extractor

`Lp_extractor.build` is the paper's canonical extractor (Definition lp-column-canonical-extractor, the masking
stated after it, and Lemma LP-extractor-symmetric-case for X products): one fixed ancilla graph a block that
measures any product of the canonical logicals of one letter by masking its connections. It reads the declared
code and its lift size (the `symmetry` declaration).

- **Lines.** The canonical X rows lie on rows of the left block, the Z rows on columns: a line is a row or a
  column that holds some. `[[468, 36, 20]]` has one line of 108 qubits a letter; the toy code `[[100, 26, 4]]`
  two.
- **Vertices.** One per fibre and position, the same vertex on every line (the paper's transversal
  identification): on line k vertex v is one data qubit, its site.
- **Edges.** Each check of the other letter that meets a line is broken into its cyclically adjacent pairs of
  qubits, the fibres in order and the terms of one fibre by exponent, so that the check closes into a cycle
  (Eq. extractor_partial_1). On `[[468, 36, 20]]`: 108 vertices, 360 edges, graph degree 10, as the paper's
  Example LP-column-canonical-extractor-C36.
- **Flux rows.** The checks' cycles, then whole orbits of cycles under the shift until the cycle space is
  spanned. The paper's set is over-complete and R-linear too, of nine orbits (324 cycles) on this code; its
  cycles beyond the checks' are not listed, and ten orbits (360 cycles of at most 8 edges) are taken here.
- **Masking.** For a product of labels S, a site is connected when an odd number of the labels of S hold it, and
  a check's edge j when an odd number of the first j + 1 of its qubits are connected (the path matching from
  the check's first qubit). Both are parities of the labels' selection bits: 252 guards on this code, of at
  most 16 labels.

The rows are a window's: a vertex check carries the letter on its connected sites and X on its edges, a
deformed check Z on its connected edges, a flux row Z on a cycle. The product of the vertex checks is the
product of the selected logicals, and the graph is connected, so nothing else is measured.

**What the readout corrects.** The edges are read in Z at the end. The conjugate row of a logical (its Z row,
for an X product) anticommutes with the vertex check of every connected site it meets: a selected label's at
the one site where its two rows meet, a residual logical's wherever its row crosses a line. With Z on a path of
edges from a root vertex to each such vertex it is kept through the merge, so after the readout it is off by
the parity of its paths' readouts, and the correction is the logical's own row of the product's letter, once
for each site, under that site's guard and that parity (`conjugate_sites`, `paths`).

**Several blocks.** A product over several blocks is measured by one graph: each block's copy, joined to the
next block's by a bridge qubit on one vertex of each. The paper states that two bridged gadgets measure the
product of their operators and refers to its reference for the adapter; one edge is the adapter without its
thickening. The staged compiler writes this (`extractors`, [QEC to System passes](QEC_TO_SYS_PASSES.md)).

**What the certificate checks.** `Lp_extractor.certify` reads the rows alone: the flux rows are cycles of rank
|E| - |V| + 1 on a connected graph, and at no label, at every label and at each single label the connected
sites are the product's support and every check of the code commutes with every vertex check. The rows are
parities of the mask, so this covers every mask. `compiler/test/lp_extractor.ml` multiplies the rows out as
Pauli operators at sampled masks, with the kept conjugates, and plants four faults.

**Not the paper's.**

| | The paper | Here |
|---|---|---|
| A check's connected edges | the lighter of its two path matchings: at most 2 of 5 on `[[468, 36, 20]]` (stabilizer weight 12) | the matching from its first qubit: up to 4 (weight 14). The lighter one is not a parity of the mask, and the listing's classical operations are parities |
| Flux rows on `[[468, 36, 20]]` | 324 in nine orbits, not listed | 360 in ten orbits |
| Soundness boosting (Step 3) | edges added until the graph is certified sound; none listed for `[[468, 36, 20]]` | not done; a graph that is not connected is refused |
| Y products, both letters in one product | the asymmetric case with bridged edges | not built: one letter a product |

## A window whose products are under selectors

A fix-up of a Toffoli is measured or not by an outcome of the same layer, and a window measures the set of
products it was built for. Neither paper says how a set chosen by outcomes is measured in parallel. What is
built here is the window for every product, with a product left out by not measuring some of its rows.

**The rows of a product.** Take a window on one block or a star, unthickened, and a product j of it. Its switch
rows are the new checks of its slots whose data letter anticommutes with the declared X or Z row of one of its
labels: for a Z factor on a label, the vertex check at that label's information qubit, the one qubit where its
X and Z rows meet, and for a two-body product also the vertex check at its port's information qubit, each
with the bridge qubit that joins the two (on a canonical basis the other declared row of a label meets its
column or row at that one qubit). Every other row of the window commutes with the declared rows of the
product's labels: the other new checks by the definition of the switch rows, a kept or deformed check because
it is a stabilizer times ancilla, a flux row because it is on ancilla alone.

**Left out.** With the switch rows of j not measured, the rows that remain commute with both declared rows of
each of j's labels, so those logical qubits are untouched. They are the rows of the paper's window for the
other products with the information vertices of j's labels punctured (the vertices of a column are all its
qubits but the information qubits of the labels not measured there), together with ancilla that stays in its
initial state: the edge of a check that meets only punctured vertices, and j's bridge qubit. So each choice
of products is one of the paper's windows. The other products' outcomes are read from the same checks as
before when no switch row of j is among them, and the frame rows stay right: a frame row names a string that
commutes with every new check, and j's own frame is read from its bridge qubit, which is 0.

**What is checked.** The surgery certificate (A-T7, `Qec_surgery_certificate.switch_rows`, `check_switch`), for
every product of a statement that carries a selector: one selector on every factor; the product has a switch
row; no switch row is among the checks another product's outcome is read from; a bridge qubit on a switch row
is on switch rows of that product alone. The staged compiler puts the preparation of each such row's check
qubit under the product's record and checks the round unit at valuations of the records
([QEC to System passes](QEC_TO_SYS_PASSES.md)). The comparison with the serial stage reads a product under a
selector as the product under that condition. A selector is one record bit (the outcome that selects a
Toffoli's fix-up) or one cell of the source register (the stored outcome under which the unlookup releases a
power product). Not built: a selected product in a thickened window (its
vertical qubits and faces at a punctured vertex), and a product whose factors are under different selectors
(a letter chosen by an outcome).

## What the certificate checks

`Qec_surgery_certificate` checks the ideal circuit, as before, and does not trust the generator:

| Check | On flux rows |
|---|---|
| A-S1 | a part's flux row names distinct ancilla of the part; a system's flux row names ancilla of its own slot and existing bridges |
| A-S2 | a flux row meets the ancilla and bridge qubits of every new check, of every slot, evenly |
| A-S3 to A-S6 | unchanged: a flux row is Z on qubits prepared in `|0>` and commutes with every row, so it adds nothing to what the window measures |
| A-T3 | the rows of a round count the flux rows of the parts and of the system |

A-T6 (a statement binds its slots to different blocks) compares blocks as linear forms
(`Qec_surgery_certificate.block_form`): two blocks of one family are different when they have the same terms and
different constants. Literal blocks are the case of no term. A statement in a loop over a run of blocks binds
`LogicData[rv_run_k + 3]` and `LogicalAncilla[k*3 + rv_run_k*12 + 109]` for each `k`; its slots are the same
literals apart in every trip. Two blocks that are not a literal apart are refused, whatever their text.

`Sysc_expand.open_window` appends a part's flux rows, then the system's flux rows of the slot, after the slot's
new checks; C2 simulates every emitted row. A slot of a system with flux rows names its bridge qubits by one
base and offsets (`bqbase`), since a thickened slot holds hundreds of them, and its round unit is named by a
digest of its bridge pattern.

## Fault-distance obligations

`Lp_surgery.certify` computes each obligation from the declared part and code. For a window over several blocks
it reads them from `Lp_surgery.joint`: the blocks side by side, the bridges as ancilla.

| Obligation | How it is decided |
|---|---|
| Elementary connectivity | one new check per data qubit, one deformation per edge qubit and per check |
| A length-`m` thickening of the layer-0 skeleton | layers are recovered from the vertical qubits; every edge has its copy and its face in each layer |
| Core hyperedges are the anticommuting checks | recomputed from the code's checks |
| Augmentation edges of weight 2 on information vertices, with their cycles | the information vertex of a label is the qubit where its declared X and Z rows meet |
| The skeleton is the punctured classical code | the declared checks are the seed's; the other vertices lie on pivot fibres |
| No logical operator on the ancilla | the symplectic rank of the merged rows: the merged code keeps `k` minus the measured operators |
| The theorem's numeric hypotheses | `m >= gamma_A` and `m t >= d` when the pivot block is invertible (Theorem formal-surgery-distance-preserving (ii), with `gamma_A` the largest column weight of `B(A')^-1`); `2 m >= d` for a monomial seed (iii) |

**Why the soundness hypothesis holds.** Write a vertex vector as `y`. If the syndrome of `y` has weight below
`t`, every augmentation pair is satisfied, since each violated pair costs `t`. The information part of `y` is
then that of a sum `h` of products, and `y + h` is supported on pivot vertices, where the incidence is columns of
`B(A')`: `|y + h| <= gamma_A |B(A')(y + h)|`. So the skeleton is `(t, 1/gamma_A)`-sound, the paper's Lemma
unconditional-soundness-canonical-matrix extended to the augmented skeleton as in its Theorem
bridged-hypergraph-parallel-surgery.

**What is cited and not proved here.** The paper's theorem, that these hypotheses give a merged code whose
dressed distance is at least `d`, and the theorem it rests on (Williamson and Yoder), that `d` rounds before,
during and after the merge then give a phenomenological fault distance of at least `d`. The input distance `d`
of the data code is an input: 20 for `[[468, 36, 20]]` is the paper's statement from an exhaustive search by a
tool this repository does not have; 24 for LP24 is an upper bound.

**What is checked independently on a small code.** `test/lp_surgery.ml` builds windows on the paper's toy code
`[[100, 26, 4]]` and searches every operator of weight below 4 on the merged code: none is a logical operator
when the window is thickened to two layers, and one is when it is not. The same search passes on a window over
two blocks of that code, bridge qubits and residual rows included (266 qubits).

**What is not claimed.** Circuit-level fault distance (the order of a check's gates, hook errors), a decoder,
a threshold, atom loss, or the success of a run.

## The pass

With `--opt surgery-windows --opt lp-windows` the window pass measures a loop's independent products block by
block: the trips that fall in a data block are one window (`Surgery_windows.block_runs`), whatever their labels,
with no orbit condition and no completion by dummy ports. A product with a port block gets a star window. The
layers and copies are `FORMALRV_LP_LAYERS` and `FORMALRV_LP_COPIES`. The canonical labels of a code are the
orbit labels of its declared `symmetry`, which `prepare_qec` passes to the pass under this option.

A unit gets windows only when every operand and loop bound of it is a literal once its loops are written out
(`Surgery_windows_pass.formal_operand`; `rv_database` counts as 0). The comparison with the serial stage reads
a unit that way and refuses any other, so a window in such a unit could not be checked. The case met: the
general form of a carry tree's pair gadget, kept beside its literal copies with the register's base a formal,
whose first loop is on literal wires and whose second is not. As two level gadgets the first was a literal
copy of its own; as one unit it had windows beside operands the comparison could not read.

A window that also measures residual rows is built only when the residual labels are idle in the whole file,
which the pass checks (`Surgery_windows_pass.residual_idle`): every logical index the stage names on a block of
the code is a literal below the number of canonical labels or a remainder by a literal at most that number, the
two forms the lowering writes a wire's label in. `prepare_qec --wires-per-block N` gives the second: a data
block then holds `N` wires on its labels `0 .. N - 1` (`Rules1.data_per_block`; LP24 with `N = 1456` still needs
40 blocks at the paper point). On the default layout, a wire on every label, the window is refused with the
label it found. The statement then lists every product (the trips' products in trip order, then one product per
residual row) in place of a family over the trips, and the residual outcomes take the bits after the trips';
nothing reads them, and they act on logical qubits no statement addresses.

**Runs of blocks (`--opt window-runs`).** Trip `r` of a loop is on wire `b + a r`. With `g = gcd(a, k)` for `k`
wires a block, the labels come back every `T = k/g` trips, `q = a/g` blocks further on. The windows of `q`
consecutive blocks that hold `T` trips, followed by shifted copies of themselves, are written as one loop over
the copies (`rv_run_<v>`):

```text
for 0 <= rv_run_k < 57:
  alloc ancilla[rv_run_k*21420 + 90286287,rv_run_k*21420 + 90288987)
  WZP2Sys WZP2Sys_412 = surgery ALL k from 0 to 36 . Z[LogicData[rv_run_k + 58][k]] Z[LogicalAncilla[k + rv_run_k*36 + 2085][0]]
      on LogicData[rv_run_k + 58], ALL k from 0 to 36 . LogicalAncilla[k + rv_run_k*36 + 2085]
      with ancilla[rv_run_k*21420 + 90286287,rv_run_k*21420 + 90288987) -> c[rv_run_k*36 + 250226,rv_run_k*36 + 250262)
  ..
```

(one statement of the whole Cain–Xu program on `[[468, 36, 20]]`, wrapped here; its extraction, decodes and split
follow in the loop body)

In copy `s` a window binds block `B + q s`. Its family runs over `v < n` with the label `a v + l0`, the same
literals in every copy since `a T = q k`, and the port of trip `r1 + T s + v`; its bands are pitched in `s`. The
outcome bits of a run are laid side by side in trip order, so a reader's bit is affine in its trip over the whole
run and its loop is cut only at the run's ends. A stride that does not divide the wires of a block gives a period
of several blocks (stride 8 on 36 wires: two blocks, nine trips), and its windows are the statements of one loop
body. The windows before the first whole period and after the last one are written one by one, as without the
option. The copies of a run act on different data blocks, ports and bands, so the loop is the windows one after
another; the staged compiler schedules its trips together (`for 0 <= rv_run_k < 57 every 0 ns`).

**What reads a window's outcome.** A loop that reads the outcome band of a moved merge is cut at the ends of the
windows (or of the run) and reads, inside one, bit `c0 + (u - r1)` of its outcome band. A read is recognized as
that band on the loop's trips, as an affine form over the loop's range: R1 writes `(r - 1)*P + c` in a loop from
1, which is not `P r + (c - P)` at `r = 0`.

## The windowed stage against the serial stage

The certificate says that a window measures the products its statement lists. It does not say that those are the
products of the loop the window replaced, each once, nor that a later statement reads the bit of the product it
read before. `Qec_window_trace` (`bin/window_trace.exe SERIAL.qec WINDOWED.qec`) checks that, and reads only the
two stages: the serial one is the same source lowered with the same options less `surgery-windows`, `lp-windows`
and `window-runs`.

Every gadget of the windowed stage that holds a window is run beside the gadget of that name in the serial
stage, as a list of logical operations with every loop expanded (a gadget gets windows only in loops of literal
bounds). An operation is a measurement of a Pauli product (a serial merge, one product of a window, a logical
readout), a preparation, a magic state, a Pauli frame update, or a store into a source record. The statements
that only realize one (physical ancilla, extraction rounds, decodes, splits) are not operations. What an
operation acts on are resources: a logical qubit of a data block, a logical qubit of a fresh `LogicalAncilla`
block, the outcome of a measurement, a cell of a source record. Operations that share no resource commute, so
two lists are the same program when, for every resource, the operations on it are the same in the same order.
That is what is compared.

**Runs of one letter.** Two measured products, or a product and a frame, also commute when each acts by one
and the same Pauli letter on every resource they share: two X products on a word, an X frame behind an X
product. The pass uses this when it cuts a loop whose trips share a word (`commuting-groups`), and the serial
stage then has the frames of an address between two products where the windowed stage has them after all the
products. So on a resource the order is compared between runs only. A run is the operations that follow one
another on the resource with one letter; a preparation, a readout, a selective merge, a read or a write of an
outcome or of a source cell is a run of its own. Two stages agree on a resource when they have the same runs in
the same order, each run the same operations in any order. Two operations that do not commute meet on some
resource where they are not in one run (their letters differ there, or one is no Pauli operation), and their
order is compared on that one: frames with `X X` and with `X Z` on two qubits are in one run on the first and
in two on the second.

A family merge (`* PROD j .. if MASK`) is one measurement: its fixed factors, and every member of its range
under the letter `X if MASK at j`, the mask as text, since a table of the program's input is not known when the
stage is compared; a letter under a condition commutes as the letter does. A loop of at most one trip on such
a mask (`for g < MASK % 2`) is its body under that condition. A condition on the input is part of an
operation's text and is no resource: nothing writes it.

Names the two stages do not share are made canonical before the comparison:

| Name | Made canonical by |
|---|---|
| A fresh `LogicalAncilla` block (the pass moves port blocks into a band of its own) | how it was created, and the operations that pair a block of its band with a data qubit: their letters, the qubit, and the operations before the run they are in on that qubit. Then, while it tells more blocks apart, the operations a block shares with other fresh blocks, under their names (of the two ancillas of a fix-up, one meets a control that every trip measures and the other its own target). Blocks left with one name are numbered in the order they are created |
| An outcome | a resource its measurement acts on (a fresh block's qubit when it has one, else the least) and the measurement's place there: the operations before its run, and how many of its kind and letter came before it in the run. A read is resolved to the measurement that wrote its bits: a serial merge's outcome is its last two record bits, a window's product `j` is bit `j` of its outcome band |

The names decide only whether two stages are found the same: under any names that are unique in a stage, equal
runs on every resource give a renaming of fresh blocks and outcomes that carries one stage to the other. A name
does not use the place of an operation inside a run on a data qubit, which a cut loop changes for the
measurements of one letter on a shared control.

A window's products act at once, so two of them on one operand are refused. A product on labels the code's
declared symmetry leaves out (the residual rows) is left out of the comparison, and any other operation on such
a label is refused. A call is a barrier: no operation moves across it, and the calls of the two stages agree in
name and in their arguments but the four frame bases (found by the callee's formals: a callee with windows
has a longer frame, and the calls after it start elsewhere). A statement the check does not model, a loop bound or an
operand that is not a literal after expansion, and a record band it cannot resolve the same way in both stages
refuse the gadget: nothing passes by default.

**What it found.** On the whole Cain–Xu program lowered with the pass as first installed, 52 of the 117 gadgets
with windows differed from their serial stage: the P and C levels of the carry tree are loops from 1, and their
frames still read the merges' old record bands, which nothing writes once the merges are in windows. The
certificate, the staged compiler and the VM had passed those stages: none of them follows a record from its
writer to its reader. The same check refuses a window over another block's trips, which the pass wrote for a
layout of fewer wires a block than canonical labels (`Surgery_windows.block_runs` took a block's trips up to the
last canonical label). Both are fixed, and tests of `test/lp_windows.ml` hold each one.

**What it does not say.** That a window's physical rounds measure its products (the certificate and the staged
compiler's C2 say that), or anything about a gadget without a window: the pass leaves those as R1 wrote them,
with larger frames.

## Thickening and what a window's correctness needs

The layers and copies of a window serve its fault distance only. The surgery certificate, the staged compiler's
simulation of every emitted row (C2) and the VM's verdict do not depend on them: a window of one layer and one
copy (the pass's default) measures the same products. The studies run the chain at both settings: the paper's
thickening where it was already compiled, one layer where a thickened window is beyond this repository's
machines (LP24 at 12 layers).

## The whole program

On `[[468, 36, 20]]` the whole Cain–Xu program is lowered with windows, admitted, compared with its serial
stage and compiled to a timed listing; the resource VM validates seven of its eight statements and, of the
exponentiation, the unit it repeats
([the study's numbers](../../FormalRV/Audit/CainXuFixedSmallerCode/Resource/Surgery/README.md#the-whole-program-with-windows)).
What stood between the 8-bit adder and the listing, in the order it was met:

| Met | Cause | What was done |
|---|---|---|
| The staged compiler passed 12 GB before it scheduled | one window statement per data block: 20,168 statements, every loop that reads them cut at each block | `window-runs`: a run of blocks is one loop (3,919 statements for 24,020 windows); one part for the ports of every window. Expansion 68 s, peak 8.9 GB for the whole compile |
| `cPrepMasked..: the members' blocks are not proved inside over LogicData[..]` | a family range whose width folded to a literal in a copy with the family's size pinned | `Sysc_expand.range_covers` proves it (test `family_range`) |
| `natural index multiplication overflow` in a family merge | the mask `2^(2086 - (j + 1))` at a literal member | compile with `seam-layer`, which keeps a wide power symbolic |
| `C6: classical_data_bandwidth load 2617056 at t=0 exceeds the machine's 305344`, and no second plan | the baseline machine's bandwidths are placeholders of 10^6; the maintenance of 1,608 blocks holds 694,656 of them and a layer of windows reads more than the rest at once | a machine with the three bandwidths at 10^12, as its other capacities are, and contracts with the same budgets. The serial schedule is the same on both machines |
| `natural index multiplication overflow` in the scheduler | a copy of the exponentiation with its 606 trips written out has a span above 2^62 ns (303 pairs of multiplications of 5.1 × 10^16 ns in the serial stage) | the copies are made at the paper point less `numMults`: the loop is `for m < numMults/2`, and the compile and the VM read 606 at the point |
| `C6 (declared spans) refused: cxModExp` | the general form of a gadget, which no call reaches once every call goes to a copy, with a loop unrolled by two over a symbolic count | `prepare_qec --closed-program` closes the program again after the copies (`Split_residues.close_after`): 249 of 327 gadgets stay |
| The compiler's checks of the finished listing passed 17 GB | C6's trip check keeps a note for every pair of operations of a loop it does not prove apart (65,121 for one layer of 720 Toffolis) | `SYSC_LISTING_CHECKS=off`: the listing is final before those checks and its text is the same. They are not run on this listing, and nor is the allocation check C5 (`SYSC_C5=off`, as for the baseline's listing); they run on the cuts, where C5 proves every separation and the trip check lists the pairs it does not prove apart (263,215 of 1,051,416 on the 8-bit adder; the loops over runs of blocks are not compared at all), which leaves their order to the VM |
| An addition of 2,086 bits took 6,408 s with windows | two of the four phases of the carry tree walk its levels downwards, and the copy pass unrolled ascending loops only: the levels on the way down kept one copy with the level a variable, without windows | `Split_residues` unrolls a short descending loop too: 82.5 s |
| A table lookup took 13,299 s of a step of 13,589 s, with and without windows | its product of high weight was one `fanLadderX` call a bit on the check qubit (9,362 s); its copy tree's levels have operands at `2^j`, no window, and were scheduled at the largest level (1,960 s each way) | `cat-labels` with `literal-families` for the product; `unroll-levels` for the tree: 135.8 s |
| The unlookup's phase grid took 142.9 s | 1,024 controlled-Z gates, each guarded by a parity of source cells, in a loop whose body is a loop of at most one trip naming the layer and the row | `unroll-levels` writes the layers out and cuts each row loop to the rows taken; the pass and `Qec_window_trace` know a record parity: 12.1 s |
| The staged compiler's simulation of the table's product had not run | on a gadget copy with the word width pinned the mask `2^(W - (j + 1))` does not evaluate, C2 took no instance and printed a side condition | with `cat-labels` the instance is taken (a `mask=input` family reads its source cells, not the mask); a product too large is simulated at its first members and its emission read gate by gate |
| The writing of the table took 108.4 s of a step of 286.2 s | one loop over the 1,024 addresses, three measurements each: every address's product is on the same word, so the loop's trips are not independent and the pass left it serial | `commuting-groups` cuts the loop into the loops of its groups: the `Z Z` of the addresses' lines are windows, the `Z` readouts run together, the products follow one another: 38.9 s. The same cut takes the power products of the unlookup (Toffolis that share a control) |
| The cut write was refused by the comparison with the serial stage | the X frames of an address come after all the products, where the serial stage has them between two; and the stage's table product, a family merge, was not read | the comparison reads a resource's operations by runs of one Pauli letter, a family merge as one measurement with its members under their mask, and names a fresh block by what it meets, not by the order of the measurements on a shared control |
| The phase fix-up was found different though it was not | a gadget with windows that calls gadgets with windows: the comparison read two of a call's four frame bases as arguments, and a callee with windows moves the bases of the calls after it | the frame bases are found by the callee's formals |
| A layer of 36 Toffolis on three blocks took 1,083 ms; every level of the adder 0.63 to 1.11 s, whatever its size | the two ancillas of a fix-up side by side, so that their two windows, preparations and readouts interleave, and the scheduler, which reads a loop's blocks as a range, runs them one after the other; the X readouts of the three ports three loops | `port-lanes` and `trip-bodies`: 784 ms, and 0.63 to 0.87 s a level |
| The three fix-ups of a layer followed one another, 130 ms each | a trip is written one fix-up after another, and cut into loops in that order the windows of a fix-up follow the frame updates of the one before, which wait for its measurements off the data | `data-first`: a trip's groups in the order data, off the data, frame updates, each moved only past groups it commutes with in the trip (in a Toffoli every product and frame update is Z on a control and X on the target). The six windows follow the legs, the measurements off the data are one loop: 526 ms |
| No layer of the adder started before the one before it had ended, though its first 240 ms are a wait | not the ancilla frame, as the note of 12 November had it: every call has its own. A frame update on a wire whose label is computed is a call of a helper passed its band's width; the helper's classical demand was then symbolic, a unit of symbolic demand is reserved at the machine's capacity, and such a unit is never a packed call. Every layer was a barrier of its caller | `frame-widths` of the staged compiler: the helper of its band's width. With `call-windows` a layer's accesses are placed at its own windows: 486 ms a layer of 36, and in an addition a layer starts 0.12 to 0.56 s after the one before it. The addition of 2,086 bits is 26.9 s |
| The release of the products of the address bits took 18.8 s of a step of 113.4 s, one trip after another | its trips share the level's address bit, and each stores a measurement in a source cell, for which `commuting-groups` left the loop alone: the cells of a source register may be read through a family's mask | `source-stores`: a store is taken when its cell is its trip's own and every read of that register in the loop is of that cell. The products of a trip's own wires and the stored measurement are windows: 3.7 s, and a step of 98.3 s |
| The table's product went through a cat state, which is not the paper's gadget | the extractor was not built | `Lp_extractor` and `extractors` of the staged compiler ([the extractor](#the-extractor)): an address of the write is 24.8 ms where it was 33.8, the write 25.4 s, a step 84.8 s |
| `qclaPRounds: call qclaPLevel: UNDECLARED gadget` with `interleave-carry` | the pass leaves the four sweep gadgets without a caller; `--closed-program` kept them and removed the level gadgets they call | `Split_residues.close_after` keeps what a gadget no call names calls |
| Two levels of a carry tree on different blocks ran one after the other; so did the levels of the lookup's copies | a frame update names its wire's block as `(rv_database + w)/36` with the base a formal, so the scheduler knew no block of a gadget's frame updates | `literal-base`: every statement without the base, which every call passes as 0. An addition of 144 bits is 10.27 s for 13.76 s; the program's addition gains little, its levels sharing blocks ([below](#the-whole-program)) |
| A layer held nine blocks a Toffoli for all its 2,085 Toffolis from its start to its end, and a step 31.4 million qubits | one loop a layer, every patch requested at the unit's start and released at its end | `magic-chunks` (loops of at most the machine's 1,160 factories) with `late-prep`, `late-holders` and `prompt-releases` of the staged compiler: 23.0 million qubits, and a step of 73.9 s |
| A small exponentiation with the program's loops (four multiplications, 18 windows, words of 16 bits) was refused by the VM: `NONUNIFORM_LOOP: universally bounded table T cannot provide an exact execution value`, two seconds into its walk | frame updates of the table write are under bits of the table, their spans were the bits times their slots, and where the write is a loop over the addresses at a literal bit `trip-clocks` gave that loop, and every loop above it, a step that reads the table; the VM is given the table by its bounds and refuses a table read in such a step, in a period and in a time stamp. The whole program's listing had no such step: its write is loops over a word's 2,048 bits, the position in an exponent, which were periods | `bit-slots` of the staged compiler: a span charges a table bit as set ([QEC to System passes](QEC_TO_SYS_PASSES.md)). The small exponentiation is validated, the VM walking the lookup with its addition once for each of its two copies |
| A Toffoli held nine blocks, of which three hold its `|CCZ>` state and six one ancilla each of its fix-ups | the fix-up of this study measured its two products with the data whatever the outcome, through two ancillas, because a window measures the set of products it was built for; each ancilla was a block of 36 logical qubits | `masked-fixups`: the paper's fix-up, one ancilla, its products under the outcome as a selector, in [a window whose products are under selectors](#a-window-whose-products-are-under-selectors); `shared-ports`: that ancilla a label of a block the trips share; `trip-outcomes`. A step is 9.3 million qubits for 23.0 million |
| The readouts of the shared blocks ran one after another, 18.6 ms each | the scheduler read a record parity over a run of syndrome bits as every record of its form | `parity-hulls` of the staged compiler |
| With the fix-up under its outcome the unlookup was slower, 11.81 s for 8.63 s at 256 addresses | a unit with a selected product outside every window keeps its guards; the Toffolis of a level share an address bit, and a product on one wire at every trip was no window; the release's CZ is under a source cell, not a record bit | a window a trip for such a product; a source cell as a selector; the guards of a unit tried one by one: 5.34 s |
| The two levels of a trip of the carry tree ran one after the other | both have windows on the block where their regions meet | `pair-levels` and `joint-windows`: one gadget, the two loops side by side, the two windows on a shared block one window. A carry tree is 9.31 s for 11.37 s with the two-ancilla fix-ups, 10.87 s with the fix-up under its outcome |
| The small exponentiation was refused by the comparison with the serial stage (`a block index (qb2 + 2)/36 is not a literal`) | the general form of the carry tree, beside its literal copies, has a pair gadget whose first loop is on literal wires and whose second names the register's base, a formal: windows in a unit the comparison cannot read | a unit with an operand or a loop bound that is no literal gets no window ([the pass](#the-pass)) |

**Where the time is.** A layer of 2,085 Toffolis takes 0.67 s in windows against 661 s one measurement after
another, a CNOT layer 0.100 s against 160 s, the whole addition 23.4 s against 7,690 s. One table lookup with
its addition and unlookup, the step the exponentiation repeats 506,616 times, is 65.5 s against 12,762 s: the
lookup 32.5 s, the addition 23.4 s, the unlookup 9.7 s. The program ends at 584.8 days (1.60 years) against
205.4 years for the same lowering without windows. On 10 November it ended at 218.9 years against 477.8: of
the 13,591 s of a step, 13,299 s were the lookup, scheduled the same way in the serial listing. On 11 November,
with the lookup's product through a cat and its copy tree in windows, it ended at 1,947.5 days, a step of
286.2 s; on 12 November, with the table write cut and a fix-up's ancillas in lanes, at 1,248.9 days, a step of
167.1 s; with the first batch of 13 November at 785.0 days, a step of 98.3 s; with its second batch at 642.2
days against 275.5 years, a step of 73.9 s. The step's qubits were 19.4 million, 21.4 million, 31.4 million
and 23.0 million with those, and are 9.3 million now, against 1.47 million for the serial listing. The serial
reference changed on 14 November as well: it has the paper's fix-up, one ancilla under its outcome, where it
had the two-ancilla form measured whatever the outcome, and one measurement after another that is shorter.

**The table's product.** The writing of the table is, for each of the 1,024 addresses, three measurements:
`Z Z` of the address's line with a fresh ancilla block, `X[anc] * PROD j . X[word bit j]` over the set bits of
the 2,048-bit word (a masked family merge: one product of up to 2,049 logical qubits over 59 blocks), and Z of
the ancilla. The window pass does not know the statement; a window of this note is a set of products of one
data qubit with one port. The paper's gadget for one product of high weight is the extractor
([above](#the-extractor)), an ancilla graph joined to a block that measures any product of its logical operators
by masking its connections; the product goes through it since 13 November (`extractors`), 20.5 ms an address.
Before that the staged compiler measured the product through one check qubit a round, coupled to the
word's bits one after another (a `fanLadderX` call a bit, 221 µs): 452.6 ms a round, 9.05 s for the 20 rounds.
With `cat-labels` it measures it through a cat state, a cat qubit for every site of every bit
([QEC to System passes](QEC_TO_SYS_PASSES.md)): the bits of one label are one loop over their blocks and one
gate layer, the 36 labels take 15 layers, and a round is 0.756 ms whatever the width. An address was then
105.8 ms, the three measurements with their blocks' rounds, and the writing 108.4 s. The members must be
literal blocks and labels for that, which `literal-families` gives in a copy with literal formals. This is not
surgery and not fault tolerant: one fault on the cat spreads to the word. With `commuting-groups`
([QPPM to QEC passes](QPPM_TO_QEC_PASSES.md)) the first measurements of the 1,024 addresses are windows over
the 29 blocks of their lines and the third run together; the products follow one another, 33.8 ms each (20
rounds of the product, then 20 rounds of the word's blocks), and the writing is 38.9 s, 4.1 s of it frames.

**The copy tree and the phase grid.** The copies of the address bits are 1,023 controlled-NOTs in a tree,
each three measurements with a fresh ancilla block (94.5 ms). Level `k` of the tree has (9 - k) 2^k gates on
different qubits, at operands `2^j`, which no window took; and the loop over the levels had one pitch, the
bound of 9 × 256 gates, 217.7 s a level, for 97 s of operations. `unroll-levels` writes the levels out, and the
copies of a level are windows: 5.6 s each way. The unlookup's phase grid is 1,024 controlled-Z gates in 32
layers of 32, each guarded by a parity of the measured word; written out layer by layer, the two products of
each gate with its ports are windows over a layer: 12.1 s where the gates took 139.6 ms each, one after
another.

**What is left.** In a step: the 1,024 products of the write one after another (25.3 s; they all act on the
word, and the paper's surgery measures one product of high weight on a block in a logical cycle, 18.2 s for
1,024 at this listing's round), the addition (23.4 s, below), the phase fix-up of the unlookup (7.6 s: the two
power products, one after the other, and the grid). In the program: the two coset preparations (62.6 days
each), 2,086 controlled additions of a constant by a ripple-carry adder (`relocAdder`), which has no Toffoli
layer, between two fan-outs of the control over the register (`cPrepMasked`, 9.3 s each, a product selected
by a constant and still measured a bit at a time); and the inverse Fourier transform (65.9 days). Those two
are 191 of the 584.8 days. And the qubits: the three ancillas of a `|CCZ>` state are a block each, of which
one logical qubit of 36 is used, those of 1,160 Toffolis at once. And the compile: three hours for the
program, where the stage of 13 November took 55 minutes.

**A Toffoli layer's time.** Read on a layer of 36 Toffolis on three blocks: 1,083 ms on 11 November, 784 ms
on 12 November, 486 ms on 13 November, 426 ms on 14 November.
- 240 ms is the wait for the layer's `|CCZ>` states. The request is the layer's first statement and touches no
  data, so with `frame-widths` and `call-windows` the layer before overlaps it. What limits the overlap is the
  factories: the staged compiler places a call with its peak demand over its whole span, so two layers run
  together only when their states together fit the machine's 1,160.
- 105 ms are the three legs (`Z Z`, `Z Z`, `X Z` with the three blocks of a state), 35 ms each, one after
  another: the three port blocks of a state are consecutive, so the ports of the three
  window groups alternate, and the scheduler compares footprints as ranges. The VM takes a loop's blocks into
  the frame around it as a range too ([its note](VM_CROSS_TRIP_IDENTITY_SOUNDNESS.md) lists bands that
  alternate among what it refuses without need), and a magic state is one band of blocks, so neither a stride
  in the scheduler's footprints nor the lanes of a fix-up's ancillas gets the legs together.
- 80 ms are the fix-ups after the legs. Until 13 November a fix-up had two ancillas and measured its two
  products with the data whatever the outcome: its windows ran beside the legs, and 69 ms were the
  measurements between the two ancillas (`Z Z` and `X X`, then their readouts: three logical cycles) and the
  frame updates. Since 14 November it has one ancilla and its two products are under the outcome that selects
  it ([above](#a-window-whose-products-are-under-selectors)): its windows start when that outcome is decoded,
  the first beside the third leg, and two more follow the legs with the readouts of the shared blocks beside
  them; the frame updates end the layer. The next layer's legs wait for these updates.

The adder ran the four phases of each carry tree one after another, 86 layers where Draper's pairing of the
phases gives about 44. With `interleave-carry` level u of the propagates is written beside level u - 1 of the
carries; the two act on different wires, and with `literal-base` the scheduler knows their blocks
([QPPM to QEC passes](QPPM_TO_QEC_PASSES.md)). A pair runs together when its two levels are on different
blocks: the first three pairs of an addition of 144 bits do (10.27 s for 15.47 s). In the program's addition
no pair does. Level s of the propagates is a region of `n/2^s` wires after the region of the level before, and
the registers start at wires 4,173, 8,346 and 10,433, so two regions meet inside a block, the two levels of a
pair both have a window on that block, and one follows the other. (The note of 13 November gave another cause,
that the two levels read the same wires as controls. They do not: level u - 1 of the carries reads level u - 2
of the propagates, level u of the propagates level u - 1.) Running such a pair together needs one window with
the products of both levels on the shared block, which the pass does not form, or level regions that start on
block boundaries, which is a change of the adder's source. That window is formed since 14 November
(`pair-levels`, `joint-windows`, [QPPM to QEC passes](QPPM_TO_QEC_PASSES.md)): a pair is one gadget, its two
loops written side by side and their two windows on a shared block one window, and it spans what its longer
level does. In the program's addition a carry tree went from 11.37 s to 9.31 s with the two-ancilla fix-ups
(a step of 69.1 s); with the fix-up under its outcome it is 10.87 s, each layer waiting for the outcomes that
select its fix-ups. The pairs whose states together exceed the factories, the first of each sweep, still run
one level after the other.

**The VM and the exponentiation.** The VM walks one table lookup with its addition in 6 to 11 minutes, and the
exponentiation is 506,616 of them in two nested loops. Its walk of the statement was stopped after 113
cpu-minutes on the listing of 10 November, as the serial listing's was after 102. A small exponentiation with
the program's loops (the row of `bit-slots` above) is validated in 87 s of cpu: the VM walks the lookup with
its addition once for each of its two copies and takes every other call from those walks, with the table
offset, the record bases and the loop index as parameters of the walk. So the VM does not need 506,616 walks
of the unit. What the whole program has and the small one has not is the window of the multiplier that the
step reads: 5 wires at `5k` of a register, whose block and position in it are `(5k + i)/36` and `(5k + i) % 36`,
not affine in the step k. The VM cuts the loop over a pass's 418 steps where those change. Its walk of the
statement on the listing of 13 November gave no verdict: it was stopped when its memory reached 16 GB, after
56.9 hours of cpu, still in the first of the 303 pairs of multiplications. It is not run on the listing of
14 November. In the first 3 hours: one parametric walk of the step (503 s), 706 cuts at that operand, 35
walks of the step for the pieces of the first pass's loop, and an hour and a half comparing the records of
the pieces. At the stop: 4,514 cuts, and all but 310 s of the cpu in the four multiply-add passes of that pair
([the study's account](../../FormalRV/Audit/CainXuFixedSmallerCode/Resource/Surgery/README.md#the-vms-verdict)).
The unit is validated as a program of its own (`--root`, and as a cut of the program).

On LP24 the count is small (1,829 windows on the canonical-label layout) and each window is large: a full
block's window has 1,456 products and as many port blocks. The stage does its serial stage's operations
(`window_trace`); its surgery certificate passed 17 GB on a 24 GB machine and was stopped. No run of blocks
repeats there (a register is two blocks). The 8-bit adder on LP24 compiles since the ports share one part
(the scheduler peaks at 5.3 GB where the compile had passed 15.5 GB) and has a VM verdict.

Not built:

- a Y factor (the paper's one-way permutation, Lemma hypergraph-intertwining-one-way);
- the inter-column gadget (Definition main-LP-intercolumn-surgery) and the magic-state injection built on it;
- the extractor's thickening against measurement errors (the paper's soundness boosting), its lighter
  matching of a check to two edges and its nine orbits of cycles, which the paper counts and does not list
  ([what is built](#the-extractor)); the seed gadgets;
- a product under a selector in a thickened window, and a product whose factors are under different selectors
  (a letter chosen by an outcome): [what is built](#a-window-whose-products-are-under-selectors) is the
  unthickened window whose products are each measured or left out;
- a magic state delivered into labels of one block (the injection above): the three blocks of a `|CCZ>` state
  stay three blocks a Toffoli, of which one logical qubit of 36 is used. The ancillas of the fix-ups share
  blocks (`shared-ports`).
