# Gidney 2025: one record-parity grid for each phaseup

Reading out a lookup output in the X basis leaves a phase that depends on the measured bits. The program
of the Gidney 2025 audit repairs this phase with one grid of `CZ` gates. Each `CZ` is guarded by the parity of the records
whose table bit is set. This document describes the grid, its Lean semantics and its cost. Paths are given from the
root of the repository.

## The grid

A lookup output has `W` bits. The readout writes them to the records `c[rb + i]`. The address is split into a low
half and a high half of `kL` and `kH` bits, and each half is expanded to a one-hot word at `lo` and at `hi`. Then
one grid removes the phase:

```
for 0 ≤ mL < 2^kL:
  for 0 ≤ mH < 2^kH:
    when ⊕ i < W . (c[rb + i] ∧ (Tbar[tb + i*2^kL + mL] >> mH) % 2 = 1):
      CZ(lo + mL, hi + mH)
```

`Tbar` holds the table by output bit: entry `tb + i*2^kL + mL` packs the values of bit `i` over the high half of the address.
The grid visits each cell once, whatever the width `W`.
A program with one masked pass for each output bit applies the same operation in `W` passes, because the gates are diagonal and commute.

The grid of `gLoop4Step.prog` is an instance, with `W = f + 1`:

```
      when ⊕ i < f+1 . (c[cb + 2^w4 - w4 - 1 + f + i] ∧ (Tbar[tOff*4096 + i*2^(w4 // 2) + mL] >> mH) % 2 = 1):
```

Four gadgets of `FormalRV/Audit/Gidney2025/Gidney2025.prog` use the grid:

| Gadget | Grids |
|---|---|
| `gUnloop3Step` | two |
| `gLoop4Step` | two |
| `gUnloop3` | one |
| `tailAfterPrimes` | one for each window |

The grid stands in the body of each gadget and is not a gadget of its own. In the Lean front end, a gadget that reads
a band of records counts as an origin of that band (`recBaseVarsOf` in `FormalRV/QParamSpec/Parser/FileAndChecks.lean`).
A separate grid gadget would then have the same record base as the readout that writes the band.

## Semantics

Records are qubits in the Lean model, and a guard is a measurement of the record wire. A cell therefore measures only the records that
its mask selects. The masked passes measure every record. The two lowered commands are not equal as
channels. They agree on every pair of basis states whose records agree, and every reachable state consists of such
pairs, because the records come from measurements.

The shared lemmas are in `FormalRV/Shor/ProgramAdapters/Semantics/Pair/ParityGridPair.lean`. The
GidneyEkera2021 audit uses them for `maskedPhaseParity`.

| Lemma | Statement |
|---|---|
| `mppCom_lower` | An elaborated grid lowers to the command `mppCom`, for all argument expressions with the stated values. |
| `mpp_pair` | On a basis pair whose records agree, each label gains the sign of its count of selected cells. |
| `mpp_super`, `mpp_super_sign` | On a superposition with fixed records, each branch gains the product of the grid signs of the records that read 1. This is the effect of the masked passes. |
| `mpp_diag`, `mpp_pair_clean` | A basis state is fixed, and a grid whose records all read 0 does nothing. |
| `mpp_pair_any` | On any basis pair, the grid multiplies by the coefficient `mppKappa`. A selected record on which the two labels disagree makes it zero. |
| `mppKappa_agree`, `mppKappa_congr` | The coefficient reduces to the two signs when the records agree, and it depends only on the wires and records of the grid. |

The lowering proofs of the four gadgets apply `mppCom_lower`. The admission proofs `ok_unloop3Step`, `ok_loop4Step`, `ok_unloop3` and the proof for `tailAfterPrimes`
unfold the parity guard (`paritySel`, `parBodyOK`); they are in `FormalRV/Audit/Gidney2025/Semantic/Compilation/Admission/`.

## Cost

The grid contains no Toffoli and no T gate. A guarded `CZ` is priced once, as three Clifford gates, whatever the number of records and the
mask (`costN?_cifPar` in `FormalRV/QParamSpec/Cost/CostEnvCongr.lean`). The program states this in two defines:

```
define czParity(n)                         = 2^(n // 2) * 2^(n - n // 2)
define cliffVent(n)                        = cliffPPTotal(n // 2) + cliffPPTotal(n - n // 2) + 3*czParity(n)
```

`gParityGrid_cost` in `FormalRV/Audit/Gidney2025/Resource/Logical/Gadgets/Loop3/VentLedger.lean` proves the count
`3 * (2^kL * 2^kH)` for an elaborated grid. `cliffVent(n)` also covers the two one-hot expansions.
The Clifford count does not include the evaluation of the parity, which is classical work of the controller.
