# The masked phase flips at spectator scope, in all three papers (2026-09-16)

Scope: `spec maskedPhaseFlips` — one text in `FormalRV/Audit/GidneyEkera2021/GE2021.shared.prog`,
`FormalRV/Audit/Gidney2025/Gidney2025.prog` and `FormalRV/Audit/CainXu2026/CainXu2026.prog`
(the transplant keeps the three parses field-equal, `TransplantedLeafSpecs.maskedPhaseFlips_matches_ge2021`).
Fifth callee row re-shaped for option A, after the two constant adders, the modular-adder
wrapper and the comparator ([the comparator note](GidneyCompareLeaf_2026_09_16.md)).

## The shape

```
∀α .
  Σ z < 2^dim . Σ u < 2^(2^kL) . Σ v < 2^(2^kH) . α(z + 2^dim*(u + 2^(2^kL)*v)) * (
    |z⟩_q[0, dim) ⊗ |u⟩_q[ppLow, ppLow + 2^kL) ⊗ |v⟩_q[ppHigh, ppHigh + 2^kH) )
```

The non-measuring form: the register word on the full register FIRST, the two bands after it (a
later factor overwrites the wires it names), the `ensures` the same family with the sign
`(-1)^(Σ mL Σ mH bit(Tbar[tOff+mL], mH)·bit(u, mL)·bit(v, mH))` on the coefficient.  Nothing is
unnamed on either side.  The `requires` (`ppLow + 2^kL ≤ ppHigh`, `ppHigh + 2^kH ≤ dim`) is
unchanged; so are the body, the resource column and every call site.

## The proof (`GidneyEkera2021/Semantic/MaskedPhaseFlips`, `HoareMaskedPhaseFlips`)

The row was already a conjugation proof per amplitude (`specTriple_of_conjugation` with the CZ
grid as the unitary, `mpf_basis_action` giving the sign on each member's basis vector); the
re-shape adds the third binder.  The member label `mpfEnc dim ppLow ppHigh kL kH z u v` writes
`z` on `[0, dim)` first; `mpfEnc_low`/`mpfEnc_high` read the two bands as before, so
`czGridMat_on_basis` gives the same exponent cell by cell.  New: `mpf_band_wires`,
`mpfPre_vector` (the writer at a member context is the label), `mpfAmplitude_value` (the amplitude
at the packed index), `mpf_term_vector` (one member), `mpfFamily_vector` (the family as a
three-fold finite sum).  `HoareMaskedPhaseFlips.block` is `PreparedAt.block_of_avoids` with
`family_covers` now covering every wire below `dim`, so no avoidance is owed; the transports to
Gidney2025 and CainXu2026 (`Audit/HoareMaskedPhaseContracts`, field equality) are untouched.

## The counterweight

`MaskedPhaseContractRegression` keeps its statement (the identity command fails the block at the
witness); the witness amplitude is Dirac at the packed indices `0` and `80` (the register word
`z = 0`, the pairs `(0, 0)` and `(1, 1)` at `dim = 4`, `kL = kH = 1`), and `input_vector` is now
`mpfFamily_vector` + `Finset.sum_eq_single` instead of a brute-force expansion.

## What is not consumed yet

The fourth loop's step, the reverse third loop and the tail take this gadget at the CHANNEL level
(`mpf_fixes_smul_pureOf`: the grid fixes every scaled basis state), not through the row; the
coherent `gLoop4Step` row planned next consumes `Gidney2025.HoareMaskedPhaseFlips.parsed_block`.
