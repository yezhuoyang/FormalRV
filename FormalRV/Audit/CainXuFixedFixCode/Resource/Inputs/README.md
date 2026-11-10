# CainXuFixedFixCode: code and machine inputs

[Back to resource findings](../README.md) · [Guide](../../README.md)

The study keeps the baseline's code, machine, contracts and parameter point. The machine
([`CainXu2026.machine`](../../../CainXu2026/Resource/System/Full/CainXu2026.machine), md5
`4a3fe5ce16c44f37e1ff43705f8e78a2`), the contracts
([`CainXu2026.sysspec`](../../../CainXu2026/Resource/System/Full/CainXu2026.sysspec), md5
`f92f628ce84892a0369c8d2235eb6d93`) and the point
([`CainXu2026.paper_point.inputs`](../../../CainXu2026/Resource/System/Full/CainXu2026.paper_point.inputs), md5
`55848d9dad49f6a6652e57fc5cde1830`) are read in place. The one input of its own is the code's declaration with
another logical basis.

## `LP24c.qec/`: LP24 with its canonical logical basis

A stage folder (md5 of the joined text `7ad830d6a8313ccb70286f8101825a0e`, 2.9 MB), written by
`lp_canonical emit LP24 --name LP24c --d 24 --pivots 0,3,6`. The seed is `A_lp24` of
[`FormalRV/QEC/Instances.lean`](../../../../QEC/Instances.lean), a 3 × 7 matrix of monomials over
`F2[x]/(x^91 + 1)`. Its 3,822 checks are the checks of the baseline's declaration
(`Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec`), as sets; only the logical rows
differ.

| Fact | Value | Evidence |
|---|---|---|
| Qubits, checks | 5,278; 1,911 X and 1,911 Z checks of weight 10 | [`../Code/LP24c.report.json`](../Code/LP24c.report.json) (`lp_canonical report`) |
| The canonical-basis criterion on the exact seed | holds: `rank B(A) = 271` of 273 rows, and 31 of the 35 choices of three pivot columns have `rank B(A[:, P]) = 271` | the same |
| Pivot columns; information columns | {0, 3, 6}, the admissible choice whose heaviest codeword is lightest; {1, 2, 4, 5} | the same |
| Canonical pairs | 1,456 = 16 · 91: one orbit of the shift for each cell of the 4 × 4 grid of information columns; label `16 t + 4 i + j` | the same; `symmetry sigma of LP24c shift=91 labels=16` (certificate check A-Y1) |
| Canonical representatives | `Z(i, j, t)` on column `j` and `X(i, j, t)` on row `i` of the left block, weights 120 to 126; a pair meets on one qubit | the same; `Code.check_wf` on the declaration |
| Residual pairs | 24, because the pivot block is not invertible (`rank B(A') = 271` of 273) | the same |
| `gamma_A` | none: the pivot block has no inverse | the same |
| Least syndrome weight of the classical skeleton | at least 2 (a monomial seed with three rows: a vertex set's syndrome has, in each row block, the parity of the set) | the same; the paper's Theorem formal-surgery-distance-preserving (iii) then asks for `2 m >= d` |
| Distance | 24 is the declaration's `d` field, an upper bound that the baseline calls LP24 by. Nothing proves a lower bound | an input |

### The residual sector

`ker B(A)` has dimension `4 · 91 + 2`: beside the 364 codewords that are 1 on one information coordinate, two
codewords are supported on the pivot columns alone. On each of the four information columns `j` of the left block
they are two `Z` operators of weight 182, and on each of the four rows `i` two `X` operators of weight 182. The
declaration names them:

| Labels | Rows |
|---|---|
| 0 to 1,455 | the canonical pairs |
| 1,456 to 1,463 | residual pairs 1 to 8: the `Z` row is a pivot-only codeword on a column (two a column), weight 182; the `X` row is its dual, weight 546 to 1,092 |
| 1,464 to 1,471 | residual pairs 9 to 16: the `X` row is a pivot-only codeword on a row (two a row), weight 182; the `Z` row is its dual, weight 546 to 728 |
| 1,472 to 1,479 | residual pairs 17 to 24: completed by elimination; rows of weight 182 to 910 |

Every residual row commutes with every canonical row. A surgery window on a column measures its two pivot-only
`Z` operators beside its products, and a window on a row its two `X` operators: they are codewords of the
classical code the window is built from, so no choice of vertices avoids them
([the construction](../../../../../docs/design/CANONICAL_LP_SURGERY.md#a-window-over-several-blocks)). A program
that uses windows must therefore leave the residual labels idle: a block holds 1,456 wires, not 1,480.

### Against the baseline's labels

[`../Code/relation.json`](../Code/relation.json) (`lp_canonical relate`), the canonical basis written in the
baseline's declared basis:

| Fact | Value |
|---|---|
| The two declarations' checks | the same set |
| The change of basis | symplectic (`T_X · T_Z^T = 1` over F2) |
| Row weights, canonical | 120 to 126 (mean 123.5), `X` and `Z` alike |
| Row weights, the baseline's declaration | `Z`: 128 to 890 (mean 397.9); `X`: 182 to 1,672 (mean 1,273.5) |
| A canonical `Z` as a product of the baseline's `Z` rows | 361 to 752 of them (mean 522.5); `X`: 334 to 586 (mean 453.8) |
| The baseline's organization | 1,456 labels in 16 orbits of the shift, and 24 fixed labels |
| Shift covariance | the change of basis commutes with the two shifts |
| Canonical rows that involve one of the baseline's 24 fixed labels | 1,183 of 1,456 `Z` rows, 1,274 of 1,456 `X` rows |

So the baseline's 16 × 91 cyclic labels are not the canonical labels under another name: the two bases split the
1,480 logical qubits into "cyclic" and "the other 24" along different subspaces, and a canonical operator is a
product of hundreds of the baseline's. The study does not translate the baseline's `.qec` stage label by label.
It lowers the same logical program again on the canonical declaration: logical wire `w` sits on label
`w mod 1480` of block `w / 1480` in both, and the label means the canonical operator here.
