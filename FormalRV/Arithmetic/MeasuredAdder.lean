import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderDef
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderCorrectness
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderResource
-- the carry-free measured adder agrees with the carry-computing one on every read/target wire.
--   `Gidney2025.prog:1658` validates that numerically over `n = 2..5`; this proves it at every
--   width, from the frame lemmas already in this lane.
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderNoCarry

/-!
# Measured Gidney ripple-carry adder family

This module re-exports the measured Gidney ripple-carry adder, which releases its carry ancillas by
measurement-based AND-uncompute (Gidney's temporary AND) instead of a second reversible Toffoli
sweep, so an add costs `n` Toffoli rather than `2n` while still computing `(a + b) % 2^bits`.
`MeasuredAdderDef` defines `gidneyAdderMeasured` and the controlled `gidneyAdderMeasuredControlled`
with their frame lemmas, `MeasuredAdderCorrectness` proves the target holds `a + b` (or
`ctrl ? (a+b) : b`), `MeasuredAdderResource` proves the `n` and `2n` Toffoli counts, and
`MeasuredAdderNoCarry` proves that the carry-free variant agrees with the carry-computing one on
every read/target wire. `MeasuredAdder/README.md` says which file holds which headline theorem.
-/
