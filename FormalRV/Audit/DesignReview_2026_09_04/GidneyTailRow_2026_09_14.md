# The Gidney2025 tail row is proved, and the spine specs are pinned (2026-09-13/14)

Two checkpoints, one lane. First the seven measuring-spine rows of `Gidney2025.prog` had their
record band pinned clean in `assumes` (a source repair; the rows were unprovable without it, see
below). Then `tailAfterPrimes`, the first of those seven, was proved as its own parsed row:
`Gidney2025/HoareTailRow.parsed_contract` binds the parsed `tailAfterPrimes` call to its lowering
and proves the `Block` under both binders and the row's own `requires`.

## 1. The spine pins (source repair, 2026-09-13)

**What was wrong.** `gUnloop3Step`, `gUnloop3HalfA/B`, `gUnloop3Round/Rounds`, `gUnloop3` and
`tailAfterPrimes` measure into a record band starting at `cb`. Their `assumes` said nothing about
that band. A record slot is a real wire, global and unshifted; a measuring block whose record slots
are unconstrained is false (the callee writes `|x⟩` into a slot that may already hold `|1⟩`, and the
`ensures` claims the slot now reads `x`). This is the same defect class as the CainXu
`unaryQROMSegCoh` pin and the earlier Gidney `gLoop2` pin.

**The edit.** Each of the seven `assumes` gained one tensor factor `⊗ |0⟩_q[cb, cb + <width>)`,
where `<width>` is the row's own declared record consumption:

| row | pinned width |
|---|---|
| `gUnloop3Step` | `2*(2^(2*w3) - 2*w3 - 1) + 5*ell + 5 + 2*(2^w3 - w3 - 1)` |
| `gUnloop3HalfA`, `gUnloop3HalfB` | `W3b * (…Step width…)` |
| `gUnloop3Round` | `2*W3b * (…)` |
| `gUnloop3Rounds` | `(W3a-2) * (2*W3b*(…))` |
| `gUnloop3` | `(W3a-2)*(2*W3b*(…)) + 2*ell + 2 + 2*(2^w3 - w3 - 1)` |
| `tailAfterPrimes` | `W1*(2^w1 - w1 + 2*D - 2) + D + W1*(2^(w1 // 2) + 2^(w1 - w1 // 2) - w1 - 2)` |

`tailAfterPrimes` also pins the two dlog work rails (`|0⟩_q[dlogBase, dlogBase+3*D : 3)` and
`|0⟩_q[dlogBase+2, dlogBase+3*D+2 : 3)`), which its `gLoop1` callee requires clean, and its
`requires` gained the two conjuncts the callee's `requires` needs at `i = P` (`offL1 = 0` and the
`lookupVal = lookup1` table agreement, quantified over `j < W1` and `addr < 2^w1`). These are
transcription repairs: the paper's tail runs after the prime loop on a fresh record band and a
cleared work register; the source simply did not say so.

**Validation.** `scripts/build/build_hoare.py --source-directory FormalRV/Audit/Gidney2025` re-elaborated
the source (`tmp/spinepins-build.log`, exit 0; survey `tmp/spinepins-survey.json`).
`tmp/validate_spinepins.py` strips exactly the pins from the edited source, region by region, and
asserts the result is byte-identical to the before-copy (`tmp/Gidney2025.prog.before_spine_pins`);
then rebuilds `FormalRV.Audit.Hoare` with `--no-cache`: **4663 jobs, verified**
(`tmp/spinepins-validation.json`). No module was new; no theorem changed.

## 2. The tail row (`Gidney2025/HoareTailRow.lean`, 2026-09-14)

**The parsed body.** `tailAfterPrimes(cb)` is `gLoop1(W1, w1, m, D, expBase, dlogBase, addrBase,
ppBase, P*primeStride, cb)` ; `for b < D { measure (dlogBase+1+3b) → cb + W1*stride + b ; cif … X }` ;
`for j < W1 { cxCascade ; powerProduct(w1//2) ; powerProduct(w1 - w1//2) ; for b < D { cif record
maskedPhaseFlips } ; powerProductRelease ×2 ; cxCascade }`. `HoareTailRow.call_lower` lowers the
whole parsed call at fuel `G + 30` to

```
command v aenv tb = useq (HoareLoop1Lowering.command (loopValues v) aenv)
  (useq (MzOutcomes.mzChain dim (dlogBase+1) 3 (mzBase v) D)
    (foldl (fun acc j ↦ useq acc (windowCom v tb j)) cskip (range W1)))
```

with every callee lowered by its own generic call lowering (`HoareCascadeContract.call_lower`,
`LookupPP.g25_pp_lower`, `HoarePowerProductRelease.parsed_call_lower`,
`GidneyEkera2021.SemanticProof.mpf_arg_lower`) and the ground-certificate route
(`groundAfter gGadgets 16 windowBody = true := by decide`) for the loop bodies.

**The rows consumed.** Every step is a cells triple (`Triple (satCells …) C (satCells …)`):

| step | row consumed | how |
|---|---|---|
| `gLoop1` | `HoareLoop1Contract.block` (the first-loop ROW) | `loop1_requires` derives the callee's `requires` at `i = P` from the tail's; `triple_of_blockAt` turns the `BlockAt` into cells; `loop1_command_avoids` frames the tail's record bands above the first loop's |
| readout loop | `HoareReadoutContracts.mz_support` (the `mzDescending` row's cells triple) | valuation `mzVal` (base `dlogBase+1`, stride 3, record `mzBase v`, width `D`), `mz_geometry` from `Layout` |
| copy / uncopy | `HoareLoop1CopyCells.parsed_registers` (the `cxCascade` row) | at the callee context; the copy command and registers do not mention `tOff`/`i`, so the callee valuation is definitionally the tail's on every name they use |
| `powerProduct` ×2 | GE2021 `SemanticProof.pp_call_cells` + `ppWhole_basis` | `pp_core`: basis support (`triple_of_basis_support`) at addresses `a % 2^kL` and `a / 2^kL` |
| phase loop | `c_eval_meas_pure` + `mpf_fixes_smul_pureOf` | `phase_core`: the record-conditioned flips are diagonal, every cell list is preserved |
| `powerProductRelease` ×2 | `HoarePowerProductRelease.release_cells` | at `relBase v j` and `relBase v j + wL v`; the release records `relC v j` split by `rel_split`/`rel_split'` |

`window_step` chains the seven statements with `triple_lists` (a cells triple between two
lists from a core triple plus `ComAvoids` for the riders); `Triple.range` folds `W1` windows with
invariant `tailState v y j` (exponent, cleared rail 1, clean address and power-product bands,
`(W1 - j)` clean release records); `tail_triple` sequences loop, readout, windows and moves
between the row's own writer cells (`input_cells`, `output_cells`: the parsed `assumes`/`ensures`
pinned by `rfl` as `tailInput`/`tailOutput`) and the invariant by `satCells_of_sub`.
`blockAt_of_cellStep` makes it a `BlockAt`; `block` discharges both binders (`y < 2^m`,
`x0 < 2^D`) under the parsed `requires`; `parsed_contract` packages lowering and block.

**What is NOT claimed.** The tail's `ensures` says nothing about the record bands (measured) or
the dlog rails 0 and 2; the proof drops them. The phase flips' *phases* are not tracked (the row
is a basis-cells row; the paper's tail is exactly that on its stated inputs). The loaded table
`Tbar` is read through `aenv` (`hT`), no property of it is assumed.

**Gates.** 14 `#verify_clean` and 8 `#chain_gate` in the module, all accepting; `parsed_contract`
cites `tailReq`, `block`, `call_lower`; `loop1_cells` cites `HoareLoop1Contract.block` and
`loop1_requires`; `window_step` cites the copy row, `pp_core`, `phase_core`, `release_cells`.

**Validation.** `tmp/validate_tailrow.py` (prior checkpoint `tmp/spinepins-inputs.json`; one new
module, `Hoare.lean` the only changed input): `lake --no-cache build FormalRV.Audit.Hoare` **4664 jobs, verified**, 1238 frozen inputs, 14 clean checks and 8 dependency gates all found accepting in the build log (`tmp/tailrow-validation.json`, log `tmp/tailrow-aggregate.log`). Fresh implementation census afterwards (`tmp/impl-census-report-tailrow.json`): Gidney2025 49 spec rows, 39 with an implementation theorem, 10 without.

## 3. What this leaves

Gidney2025 rows still without an implementation theorem: `gApproxModexp`, `gQftMeasure`,
`gLoop4`, `gLoop4Step`, `gUnloop3`, `gUnloop3Step`, `gUnloop3Rounds`, `gUnloop3Round`,
`gUnloop3HalfA`, `gUnloop3HalfB`. The six `gUnloop3*` rows and the two `gLoop4*` rows are
measuring loops of the tail's kind (cells rail, record pins now in place). `gQftMeasure` is a
superposition readout and needs the outcomes lane, not the cells rail. `gApproxModexp` is the
program's top unit and needs all of them.
