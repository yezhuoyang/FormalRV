# Every reachable gadget of the three papers now carries a `spec` block (2026-09-12)

**What is new.** Eleven reachable gadgets had no `spec` block, so no obligation existed for them
in the sources: CainXu2026's `cxIQFTRead`, `unaryQROMSegCoh`, `cxPhaseFixup`, `cxUnlookup`,
`cxLaAt`, `cxMultiplyAdd`, `cxMultiplication` and Gidney2025's `gUnloop3HalfA`, `gUnloop3HalfB`,
`gUnloop3Round`, `gUnloop3Rounds`. All eleven now have blocks in `CainXu2026.prog` /
`Gidney2025.prog`; the source bindings were re-elaborated (`scripts/build/build_hoare.py`) and the
whole `Audit.Hoare` aggregate rebuilt.

**How each block was written.**

- `cxIQFTRead`, `cxUnlookup`: the GE2021 blocks of the byte-identical counterparts
  (`gIdealIQFTRead`, `ge2021Unlookup`), parameter lists identical; the `cxUnlookup` body only
  reorders the two power products past the position measurements, which commute.
- `unaryQROMSegCoh`: the GE2021 block with `ctrl` renamed to `ctrlIdx` (CainXu's parameter name);
  the three `define`s it needs (`segWord`, `segExtent`, `xorLow`) were transplanted into
  CainXu's header.
- `cxPhaseFixup`: new, in the per-`(a, i)` basis shape of `ge2021Unlookup`: position wire
  `bit(T[tOff + a], i)` in, `|0⟩` out, the two power-product bands filled with
  `Σ S . ppSpec(…)*2^S`, outcome `Pr[c[cb + i] = 1] = 1/2`.
- `cxLaAt`, `cxMultiplyAdd`, `cxMultiplication`: the GE2021 blocks of `gLaRwAtLoaded`,
  `gMultiplyAddRwLoaded`, `gMultiplicationRwLoaded` with the CainXu conventions of the already
  specced `cxModExp`/`cxLaRunwayAt`: `ctrlIdx`, the QCLA scratch zone `|0⟩_q[anzBase, …)` with
  its two ordering conjuncts, the `2 < pieceLen ∧ 2^lg ≤ pieceLen ∧ pieceLen < 2*2^lg` guard,
  and CainXu's `lg`-bearing cost defines.
- `gUnloop3HalfA/B`, `gUnloop3Round`, `gUnloop3Rounds`: generated mechanically from the existing
  `gUnloop3Step` block: the step's `requires` instantiated at each trip (`j`, `k`, `tOff`,
  `rOff`, `cb` substituted from the call), quantified over the trip counter; the step's
  `assumes`/`ensures` shape (`|addr⟩ ⊗ |0⟩_pp`, plus the clean help carry); the vent and swap
  frame conditions added at the round. These follow the step block's own convention and are
  exactly as weak as it is.

The obligations are now stated; none of the eleven is proved yet (they appear as rows without an
implementation theorem in the census).

`Audit.Hoare` passes **4652 jobs**, exit 0. Evidence: `tmp/gespec-validation.json`,
`tmp/gespec-inputs.json`, `tmp/cx-specs-build.log`, `tmp/g25-specs-build.log`. The two source
edits are exact insertions (verified against the pre-edit copies); `missingSourceRows` is now
**CainXu 0 / Gidney2025 0 / GE2021 0** in the regenerated
`RecursiveContractCoverage.json`.

## Boundary, stated exactly

- The `.qppm` artifacts of both papers are now stale against their `.prog` (they are another
  owner's responsibility; `progc --check` already reported 17 differing listings before this
  edit).
- The eleven new rows are unproved. The CainXu QROM subtree mirrors GE2021's, whose own rows
  (`unaryQROMSegCoh`, `gLaRwAtLoaded`, `gMultiplyAddRwLoaded`, `gMultiplicationRwLoaded`) are
  also unproved; `cxIQFTRead`/`cxUnlookup` have proved GE2021 twins that could be transported.
- Gidney2025's measuring spine remains unproved (`gLoop4Step`, `gUnloop3Step`, …).
