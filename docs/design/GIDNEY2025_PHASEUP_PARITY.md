# Gidney2025: one record-parity grid per phaseup

Owner decision 2026-10-09 (formalrv-cd; continued by formalrv-e1). Status: installed 2026-10-09. The
source, `.qppm`, root `.qec`, the resource ledger and the semantic proofs are repaired, the targeted Lean
build is green, and the cold listing validates at 28.42 d
(`Resource/Inputs/Counterfactual_q1500k_parity`). Worked on branch `g25-phaseup-parity`.

## Why

Each phaseup that cleans a measured lookup output ran one masked phase-flip pass per measured output
bit `b`, each under its own record, `for b < W: when c[rb + b]: maskedPhaseFlips(kL, kH, lo, hi,
tb + b*2^kL)`.
- In the compiled cold schedule that is 2 × 22 passes of 14.0 ms per unloop-3 step and 2 × 34 of
  7.0 ms per loop-4 step.
- That totals 11.48 of the 57.17 days (Gidney2025 runtime attribution, 2026-10-08).

The flips are diagonal and commute, so one grid in which each CZ is guarded by the parity of the
records whose table bit is set does the same, as GE2021's `maskedPhaseParity` and CainXu2026's
`cxPhaseFixup` already do:

    for 0 ≤ mL < 2^kL:
      for 0 ≤ mH < 2^kH:
        when ⊕ i < W . (c[rb + i] ∧ (Tbar[tb + i*2^kL + mL] >> mH) % 2 = 1):
          CZ(lo + mL, hi + mH)

- **Sites:** `gUnloop3Step` (two grids), `gLoop4Step` (two), `gUnloop3` (one), `tailAfterPrimes`
  (one per window).
- **Counts.** `N_T` is unchanged (878,807,443). `N_L` drops from 2.39·10¹¹ to 2.00·10¹¹.
- **Cost defines.** The Clifford defines change: `czVent` becomes `czParity(n) = 2^(n//2)·2^(n − n//2)`,
  and `cliffVent(n)` loses its table arguments.

**Inline, not a gadget.** A gadget call that reads a record band counts as a record origin in the
Lean front end (`QParamSpec/Parser.lean`, `recBaseVarsOf` reads `recReads`). Its base then collides
with the band's writer: in `gLoop4Step` both `mxDescending` and the grid open at `c[cb+2^w4-w4-1+f]`.
Inline, the reads belong to the caller, as the per-bit loops' did. The front end accepts the program.

## The Lean repair (about 30 modules)

**Fact to work from.** Records are qubits; `cif`/`cifPar` lower to `Com.meas` on the record wire.
- The new grid measures record `k` only in cells whose mask bit is set. The old loop measures every
  record.
- So the two lowered commands are **not equal as channels**. They agree on every basis pair
  `|f⟩⟨g|` whose records agree, which every reachable state satisfies, because records come from
  measurements.

**Reuse** (GE2021, `GidneyEkera2021/Semantic/FullState/Lookup/MaskedPhase.lean`):
- `parCell`, `mppCom`, `czCom_pair`, `parCell_pair`, `ascCom_sign`, `mppCount`;
- `mpp_pair`, which is generic in the mask;
- `mpp_lower`, the template for the inline grid's lowering.

The table indexing differs: GE2021 uses `tv*(W*2^kL) + k*2^kL`, Gidney2025 `tb + k*2^kL`. Generalise
`mppMsk`, `parN` and `mppCount_word` with an offset parameter.

**Lemmas:**
1. `grid_lower`: the inline grid's `elabAt … |>.toBaseCom … = some (mppCom dim msk lo hi rb W (2^kL)
   (2^kH))`, with `msk k i j := (Tbar (tb + k*2^kL + i)).testBit j`.
2. `grid_pair_eq_perBit`: on `outerOf dim f g` with records agreeing on `[rb, rb + W)`, `mppCom`
   equals the old per-bit `foldl` of `Com.meas (rb+k) (mpfCom …) cskip`. From `mpp_pair` and
   `range_phase_pair`/`cif_pair_channel`/`czGridMat_on_basis`/`cifKappa_records`; the exponents are
   equal by `Finset.sum_comm`.
3. A superposition corollary of (2), for records fixed across the support.
4. For pair-form consumers (below): a no-agreement pair lemma for `mppCom` (a product of per-cell
   `cifKappa`s).

**Consumers, by kind:**
- **(a) Lowering** (`toBaseCom … = some cmd`).
  - Modules: `HoareUnloop3StepLowering` (`phaseCell`, `phaseCom`, `phaseACmd`, `phaseLoopA/B`),
    `HoareLoop4StepLowering`, `HoareUnloop3TopLowering` (`ventCmd`, `vent_lower`), `HoareTailRow`
    (`phaseCom`, `window_lower`, `mpf_call_lower`).
  - Redefine each phase command as an `mppCom` instance and prove it with lemma 1. Fuel offsets in
    `instantiated_lower` move.
- **(b) Superposition with fixed records** (rewrite with lemma 3).
  - `HoareUnloop3StepCells` (`vent_family`, `products_vents_family`), `HoareLoop4PhaseConsume`
    (`vent_fold`), `HoareLoop4StepProducts` (`vent_family`), `HoareLoop4TailRows` (`phaseA_step`,
    `phaseB_step`), via `HoareMaskedPhaseConsume.row_on_superposition`.
  - Clean-record cases: `TailFramedStages.phaseCom_zero`, `HoareUnloop3TopCells.t7`.
- **(c) Pair form for every `f, g`.**
  - Modules: `HoareUnloop3StrictSuffix` (`vent_loop_pair`, `ventPhase`, `suffix_pair`,
    `ventPhase_congr`, `suffix_stage`), the `HoareLoop4StepSuffixPairs`/`Stages` copies, and
    `HoareUnloop3TopProducts.vent_loop_pairT`.
  - These statements are false for the new command on record-disagreeing pairs. Redefine `ventPhase`
    as the new command's own per-pair factor (lemma 4); `ventPhase_congr` should still hold, and
    `ventPhase_signs` follows from lemma 2 under its existing agreement hypotheses.
- **Admission, resource and pins.**
  - Admission: `Compilation/Admission/{Leaves (ok_flips), Contracts, Top}`.
  - Resource: `Resource/Logical/Gadgets/{Loop3, Tail, OnePrime, Leaves, Approx}`,
    `Summary/ResourceProof`, `Witnesses/*` (the Clifford defines changed).
  - Regenerated pins: `PrintedSpec`, `ArtifactMeetsSpec`, `EndToEnd`, `GadgetRows/Defs`.
- **Retire.** `maskedPhaseFlips` (gadget, spec, `HoareMaskedPhaseConsume`, `TransplantedLeafSpecs`
  entry, `czMasked`) is no longer called; delete it once nothing reads it.

## Measuring the effect

- Cold `.qec` from the branch `.qppm`: the 2M point's recipe, with a loose system contract for any new
  gadget.
- **Inline form, measured (2026-10-09).** Branch `.qppm` (md5 `97b5655e` joined) → cold `.qec` by the 2M
  point's recipe (md5 `017c300a`) → staged compiler with the installed dyadic-clocks fix (`a1fea066`), the
  S-CCX point's machine (1.5M qubits) and `Counterfactual_q3M_cdb/gadgets.sysspec` (no new contract: the
  grid is inline). 38 min; C2 0 unverified, C5 35,124 separations, C6 878,122 pairs, 0 not proved, the
  same 82 overlapping loops to the VM. Listing md5 `ecab4714`.
- Installed VM `9dabe3ba`: RESOURCE_VALIDATED, **2,455,618,125,564,004 ns = 28.42 d**, 1,116,399 peak
  qubits, every service reservation unchanged (the gadget form measured 2,455,617,834,660,964 ns).

## Repair as done (2026-10-09)

**Shared lemmas** (`FormalRV/Shor/ProgramAdapters/Semantics/Pair/ParityGridPair.lean`, which defines `mppCom`):
- `mppCom_lower`: an elaborated grid, at any argument expressions whose values are as stated, lowers to
  `mppCom`. Every site's lowering is one application (`Circ.substE` filters the binders `mL`, `mH`, `i`;
  the `simp` sets need `GPred.subst`).
- `mpp_super`, `mpp_super_sign`, `mppCount_sign`: on a superposition whose records are fixed, each branch
  gains the product, over the records that read `1`, of that record's grid sign. This is the old per-bit
  loop's statement, so `vent_family` keeps its statement at every site.
- `mpp_pair_any`, `mppKappa_agree`, `mppKappa_congr`: the pair form. `ventPhase` is redefined as the
  product of the two grids' `mppKappa`; `ventPhase_congr` and `ventPhase_signs` keep their statements
  (the latter through `mppKappa_agree` and `grid_sign_self`, under its existing record-agreement
  hypotheses).
- `mpp_diag`, `mpp_pair_clean`: a basis state is fixed; clean records do nothing (`t7`, `phaseCom_zero`).

**Per site.** `phaseCom` becomes `mppCom` with `phaseMask`; `phaseCell` and the masked-phase spec-row
plumbing (`HoareLoop4PhaseConsume`'s row, `PhaseRows`, the unloop-3 `phaseValues`/`phaseContext`,
`vent_body_pair`, `vent_cell_pair`) are deleted. `HoareLoop4PhaseRows` is deleted.

**Admission.** The four sites' `ok_*` proofs unfold `paritySel`, `parBodyOK` and the leaf helpers, as
GE2021's `ok_parity` does.

**Lake.** `scripts/build/build_hoare.py` did not refresh `lib_rows_def` readers after a `.prog` edit
(fixed on main, `a42fb9b3`); a stale `GadgetRows/Rows` looked like a kernel mismatch in F5, F6, InstFacts.

## Retirement and installation (2026-10-09)

- **Retired.** `maskedPhaseFlips` had no caller. Deleted with it: its `.prog` and `.qppm` members, the
  `czMasked` define, `HoareMaskedPhaseConsume`, its `TransplantedLeafSpecs` row, its admission contract
  (`preFlips`, `ok_flips`), and `Loop3`'s per-bit ledger (`czVentN`, `gVent_band_cost`, …).
- **Pins moved.** The program has 52 gadgets (`gGadgets_count`, `artifact_gadget_count`). `SpecText`
  has 51 source spec rows and 53 artifact rows. `HoareUnloop3RoundMaps` now imports
  `GidneyEkera2021/Semantic/FullState/Arithmetic/Cascade` (`swapRegSN`), which it had reached through the
  retired module.
- **Regenerated.** The root `.qec` (md5 `d5398505`): the compiler at `8940e15c` reproduces the previous
  root stage `51493794` byte for byte from the previous `.qppm`. Also regenerated: `Inputs/Paper/gadgets.sysspec`
  (the `maskedPhaseFlips` contract is gone; `paper.machine` is unchanged).
- **Build.** `lake build FormalRV.Targets.Gidney2025` and `Semantic.Compilation.SpecText` are green.
- **Point.** `Resource/Inputs/Counterfactual_q1500k_parity`: cold `.qec` `713b41c1` and listing `f807fada`,
  compiled by `8940e15c`. The installed VM `9dabe3ba` returns RESOURCE_VALIDATED, 2,455,618,125,564,004 ns =
  28.42 d, with 1,116,399 peak qubits. Both files equal the branch measurement's (`017c300a`, `ecab4714`) up
  to the numbering of the specialised loop names.
