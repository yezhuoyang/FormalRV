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
| The windows of a program: `prepare_qec --opt surgery-windows --opt lp-windows` | `Surgery_windows_pass` (`shape_of`, `plan_loop`), `Surgery_windows.block_runs` | `bin/prepare_qec.exe` | `test/lp_windows.ml`; the studies' layer and adder runs |

Nothing changes unless `lp-windows` is selected or a declaration holds a `flux` row.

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
residual label of a block a window touches.

## What the certificate checks

`Qec_surgery_certificate` checks the ideal circuit, as before, and does not trust the generator:

| Check | On flux rows |
|---|---|
| A-S1 | a part's flux row names distinct ancilla of the part; a system's flux row names ancilla of its own slot and existing bridges |
| A-S2 | a flux row meets the ancilla and bridge qubits of every new check, of every slot, evenly |
| A-S3 to A-S6 | unchanged: a flux row is Z on qubits prepared in `|0>` and commutes with every row, so it adds nothing to what the window measures |
| A-T3 | the rows of a round count the flux rows of the parts and of the system |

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

A window that also measures residual rows is built only with `--opt lp-idle-residual`, by which the caller
states that the residual labels of every block hold no wire of the program; the pass does not prove it. The
statement then lists every product (the trips' products in trip order, then one product per residual row) in
place of a family over the trips, and the residual outcomes take the bits after the trips'; nothing reads them.
Without the option the window is refused.

Not built:

- a Y factor (the paper's one-way permutation, Lemma hypergraph-intertwining-one-way);
- a layout that leaves the residual labels of a code unused (LP24 would hold 1,456 wires a block, not 1,480), and
  a proof that a program's wires avoid them: `lp-idle-residual` is a statement of the caller;
- the inter-column gadget (Definition main-LP-intercolumn-surgery) and the magic-state injection built on it;
- the extractor and the seed gadgets (graph surgery for one product of high weight).
