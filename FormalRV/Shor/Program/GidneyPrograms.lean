import FormalRV.Shor.Program.GidneyPrograms.GadgetLibrary
import FormalRV.Shor.Program.GidneyPrograms.Tests

/-!
# GE2021 and Gidney 2025 gadgets in the minimal circuit language, with fast tests

This module shows that the minimal core of `GateLang` is enough for both papers: everything is an
ordinary circuit, with no `prim` and no paper-specific primitive. Its gadget library `gidneyGadgets`
builds the papers' composite operations from `X`, `CX`, `CCX`, `H`, `Rz`, measurement and classical
feedback: `npar_H` as a loop of `H`, `QFTinv` as the semi-classical `scIQFT`, `measure_phase` as a
loop of `measure`, `phaseup` as an AND ladder with `CZ` leaves, `cosetPrep` as `H` on the runway
band plus a controlled modular add, and `mz` as `measure q c ; cif c (X q)`. The measured
AND-uncompute release cell `measANDNRelease` is an X-basis measurement with a conditional phase
fixup, as both papers describe, with the negative controls `zBasisReleaseControl` and
`measNoFixupRelease`. The tests define the paper's EXOR transform `tbarGE` and its table-slice
family `tbarGEAt`, `tbarFamGE` (`tbarGEAt_zero`, `tbarFamGE_below`) and check by `#guard` the
corrected carry release, the cost column of the corrected adder, the coset preparation, the
power-product release and the GE2021 measured unlookup. The module holds gadgets only, no top-level
program; `Gidney2025PaperCost` gives the acceptance test for a program's Toffoli count.

`GadgetLibrary` holds the harness, the release cells and `gidneyGadgets`; `Tests` holds the
`#guard` checks.
-/
