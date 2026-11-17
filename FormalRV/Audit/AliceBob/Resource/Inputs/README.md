# Alice & Bob: inputs

[Resource findings](../README.md) · [Guide](../../README.md)

| File | Content |
|---|---|
| [RepetitionCat.codes](RepetitionCat.codes) | The repetition blocks of the repetition-cat chip at the distances of the paper's Table `tab:rep_cat_recap`: `RepCat13`, `RepCat15` (the paper's choice at `p_Z = 5·10⁻⁴`) and `RepCat17` (at `10⁻³`). Written by `export_alicebob_codes`; `git diff --exit-code` after running it is the comparison. |
| [LdpcCat.codes](LdpcCat.codes) | The block of the LDPC-cat chip's headline, `LdpcCat16w717 [[5045, 1434, 16]]` (md5 `d1c7112e0f1560ef4e3ebbfcf3bb0fde`): height 7, 717 columns, open lateral boundary. Written by `export_alicebob_codes REPETITION.codes LDPC.codes`. The block of the LDPC-cat chip's encoded stage, `AliceBobLdpc.qec`, which holds the program's exponent and discrete-logarithm register on it ([Standard_ldpc_cat](Standard_ldpc_cat/README.md)). |
| [Instance/](Instance/README.md) | `rsa2048.inputs`, the program's parameters at the paper's point with a residue system of 22,658 primes of 20 bits, and `spec.args`, the registers the stages are specialised at. Written by `export_alicebob_instance`. |
| [Standard/](Standard/README.md) | The machine of the repetition-cat chip by the standard of the seven audits, the recipe of the listing and the resource VM's verdict on it. |
| [Counterfactual_services/](Counterfactual_services/README.md) | The repetition-cat chip's stages with more scheduling options on larger service capacities. |
| [Standard_ldpc_cat/](Standard_ldpc_cat/README.md) | The LDPC-cat chip: the layout of the program on the block `[[5045, 1434, 16]]` (the exponent and the discrete-logarithm register) and repetition blocks of distance 13, the machine by the same standard, the recipe, the listing `AliceBobLdpc.sysprog` and the resource VM's verdict on it (11.57 days a run on 23,619 qubits), the covering statements and the overlap check. |
| [Counterfactual_exponent_block/](Counterfactual_exponent_block/README.md) | The same recipe with the exponent alone on the block (7.81 days a run on 22,571 qubits): layout, machine, compile report and verdict; the stages are written by the recipe. |

## The frame of the catalog

The paper's repetition code has the checks `X_i X_{i+1}`, a logical `X` of weight one and a logical
`Z` of weight `d`, and the paper holds its registers in the X basis (its "color-changed"
convention, Sec. `ssec:colour_changed`). The catalog renames `X` and `Z` on every cat qubit: the
checks are `Z_i Z_{i+1}`, the logical `Z` has weight one, the logical `X` has weight `d`, and the
registers are in the Z basis. Under this renaming

| In the paper | In the catalog's frame |
|---|---|
| phase flip, the corrected error | bit flip |
| bit flip, assumed absent | phase flip |
| X-parity measurement by lattice surgery | Z-parity measurement |
| transversal CNOT from `a` to `b` | transversal CNOT from `b` to `a` |
| `\|CxCxX⟩`, `\|i⟩` | `\|CCZ⟩`, a Y eigenstate |
| preparations of `\|0⟩`, `\|+⟩`; X and Z measurements | preparations of `\|+⟩`, `\|0⟩`; Z and X measurements |

The bracket `[[d, 1, d]]` states the distance against the corrected error only: the logical `Z` of
weight one is the paper's weight-one logical `X`, unprotected by design. Nothing in the catalog
grammar or its checkers was changed for these blocks.

## The LDPC-cat block

`LdpcCat.codes` is in the same frame. Qubit `717 y + x` is the cell in row `y` (0 at the bottom) and
column `x` of the strip; the 26 staircase cells follow, by row and column (11 left of column 0, 15
right of column 716). Each cell above the two bottom rows carries one Z-type check, its shape cut where
it leaves the block: 3,590 checks of weight 4, 8 of weight 3 and 13 of weight 2. Logical qubit
`2x + y` has its logical `Z` on the cell `(y, x)`, its tip, and its logical `X` on the codeword that
grows from that tip: weight 17 from the bottom row, 16 from the row above it. The paper's `X_L` is this
logical `Z`, and its `Z_L` this logical `X`.

The distance 16 in the bracket is that of the strip of unbounded width (finding A6), which the block
keeps: each of its codewords is one of the strip. The shapes are read from figures of
arXiv:2401.09541; that they reproduce the paper's paddings, staircase qubits and distances at all three
heights is the check on that reading.
