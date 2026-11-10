# CainXuFixedFixCode: surgery windows on LP24 and the Toffoli layer

[Resource findings](../README.md) · [Guide](../../README.md) · [Inputs](../Inputs/README.md) · [The construction](../../../../../docs/design/CANONICAL_LP_SURGERY.md)

The windows are the same construction as for the [smaller code](../../../CainXuFixedSmallerCode/Resource/Surgery/README.md),
with two differences that follow from LP24's seed.

**Thickening.** The pivot block of LP24 is not invertible, so the paper's soundness bound `1/gamma_A` does not
exist for it. The seed is monomial with three rows, so every nonzero syndrome of the classical skeleton has
weight at least 2, and the paper's Theorem formal-surgery-distance-preserving (iii) asks for `m` layers with
`2 m >= d`: **12 layers at the assumed distance 24**, against 4 for the smaller code. A weight-2 edge between
blocks has 2 parallel copies, enough to keep the least syndrome weight at 2. This is the conservative thickening
the theorem licenses; a sharper bound for this seed would need its expansion, which is not computed.

**Residual rows.** Every window on a column of a block also measures that column's two pivot-only `Z` operators,
and every window on a row its two `X` operators ([the residual sector](../Inputs/README.md#the-residual-sector)).
The window's system lists them as products of their own, with outcome bits nothing reads. The lowering builds such
windows only under `--opt lp-idle-residual`, the caller's statement that no wire of the program sits on a
residual label.

Receipts are stored as for the smaller code: the tool's report (admission, sizes, obligations) and the VM's
report of the compiled window, on the baseline's machine.

## Single windows

`reproduce.sh OUT windows`; receipts in [`Windows/`](Windows).

| Window | `column0` | `star1` |
|---|---|---|
| Products | `Z` of the 364 canonical labels whose operators lie on one column of a block (grid column 0: four rows of 91 positions) | `Z` of label 0 of a block times `Z` of label 0 of a second block |
| Also measured | the column's 2 residual `Z` rows | 2 residual `Z` rows on each block's column |
| Layers; copies | 12; none (no weight-2 edge) | 12; 2 |
| Vertex checks; ancilla qubits; flux checks | 7,644; 10,283; 3,003 | 6,576; 12,604 (46 of them bridge qubits); 6,040 |
| Rows a round | 14,469 | 20,260 |
| The merged code | `[[15561, 1114]]` = 1,480 - 366 logical qubits; checks of weight at most 11 | `[[23160, 2955]]` = 2,960 - 5 |
| Certificate | admitted | parts and system admitted |
| Obligations | 7 of 7 hold | 7 of 7 hold |
| Staged compile (check C2) | 3 minutes; 14,469 emitted rows of one round unit measure their merged rows | 62 s; 20,260 emitted rows of two round units |
| **VM** | **`RESOURCE_VALIDATED`: 13,905,000 ns, 62,790 qubits** (2,494 cpu-seconds) | no verdict: the walk was stopped at a footprint of 9.3 GB after 62 s |

`column0` is the most a single window on LP24 can do: a quarter of a block's canonical labels in 24 rounds of
0.58 ms, with an ancilla of 1.9 times the block. Its listing has md5 `90996bbf4d0ccf2f9481221c5bef3708`, which
the stored verdict names. The VM needs a great deal of memory for these windows: a second run on the same listing
was stopped at 17 GB, and the walk of `star1` was stopped at the 9 GB this shared machine could give it. The
[smaller code's](../../../CainXuFixedSmallerCode/Resource/Surgery/README.md) 37-block window takes the same VM 19
seconds. `reproduce.sh OUT windows` runs both walks to the end and needs that memory.

## The Toffoli layer

`reproduce.sh OUT layer`; receipts in [`Layer/`](Layer). The same program as for the smaller code and the
baseline comparison: `qclaInitG(12, 0, 12, 1, 23)`, twelve Toffolis on 36 wires, which are the canonical labels 0
to 35 of one LP24 block; each CCZ state arrives on label 0 of three further blocks. The residual labels of all
these blocks are idle, so the premise of `lp-idle-residual` holds for this program.

| | Serial lowering | With windows |
|---|---:|---:|
| `.qec` stage (md5) | `8bdeaac680a7cbd3b042461f6be559bb` | `61e8d094422dc90ab50b209592b593c1` (14.2 MB) |
| Windows | none | 9 windows of 5 shapes, each a data block and 12 port blocks |
| Products of a window | | 12 of the program and 32 residual rows (8 on the data block's four columns, 2 on each port block); 30 residual rows for an `X` window (three rows of the data block) |
| A window's ancilla | | 101,016 qubits, 552 of them bridge qubits; 150,846 rows a round (49,686 code checks, 52,704 vertex checks, 48,456 flux checks); an `X` window: 94,737 qubits and 144,567 rows |
| The merged code | | `[[169630, 19196]]`: 13 blocks and the ancilla, 19,240 - 44 logical qubits; checks of weight at most 11, qubits of degree at most 14 (the code: 10 and 14) |
| Certificate | | the stage's surgery statements admitted (A-T1 to A-T6); 5 of 5 systems admitted |
| Obligations | | 35 of 35 hold: 12 layers, 2 bridge copies, least syndrome weight 2, `2 m = 24 >= d` |
| Staged compile | 56 s, 1.9 GB | **not finished**: stopped after 47 minutes at 7.1 GB |
| **VM runtime bound** | **14,206,020,000 ns** | none |
| **VM peak qubits** | 45,152 | none |

So the layer on LP24 has a certified windowed stage and no timed listing. The measurement behaviour of its nine
windows is established on the ideal circuit and the theorem's hypotheses are checked; its time and its qubits
are not measured. The lowering reserves 2,229,084 ancilla qubits for the gadget's windows, an allocation of
disjoint bands and not a peak. For scale, the same layer on the smaller code needs 6,864 ancilla qubits a
window and takes 1.01 s.

The same cut on the baseline's declared basis, serial (`reproduce.sh OUT baseline` of the
[smaller-code study](../../../CainXuFixedSmallerCode/Resource/Tools/reproduce.sh)): 41,971,236,000 ns on 45,152
qubits. The canonical basis alone makes the serial layer 2.95 times shorter.

## The whole program

Not lowered with windows. The program's 57,865 wires fill the 1,480 labels of each of 40 blocks, residual labels
included, so the premise of `lp-idle-residual` is false for it. The missing piece is a layout that places 1,456
wires a block and the proof that a lowered program's wires avoid the residual labels; `Code.block` has one logical
dimension `k`, and the lowering derives a wire's block and label from it. At the paper point the layout would cost
no block: 57,865 wires need 40 blocks at 1,456 a block as they do at 1,480. That layout is the
first open obligation of this study's parallel result; the second is the compile time of windows of this size.

## What a window does not establish

As for the smaller code: the certificate is about the ideal circuit; the obligations are the hypotheses of a
cited phenomenological theorem at an assumed distance, and here the assumption is weaker still, since 24 is only
an upper bound on LP24's distance. If the true distance is `d' < 24`, the same windows satisfy the theorem's
hypotheses for `d'` and preserve `d'`, not 24. Nothing bounds circuit-level faults, names a decoder, or accounts
for atom loss.
