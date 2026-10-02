# The shared-copy arithmetic lane: five rows restated at basis inputs and proved from their callees (2026-09-12)

**The five shared-copy arithmetic rows of the CainXu2026 source (`relocMajChain`,
`relocUmaChainRev`, `ctrlAddConst`, `mulAccConst`, `mulAccConstLow`) are now proved for the
actual lowered gadget bodies, each from the rows of the gadgets it calls, and the relocated
adder row `relocAdder` and the masked-prep row `cPrepMasked` sit under them as consumed
rows.** Every parsed-call theorem of the lane cites the `Block` theorem of every row its gadget
body calls and none of the legacy inlined driver proofs (`tmp/shared-consumption.json`).

`Audit.Hoare` passes **4631 jobs**, exit 0, with **1206 frozen inputs** and exact import
closure matching. The modules added here pass 7 clean-proof checks and 7
dependency gates. Evidence: `tmp/shared-rows-validation.json`, `tmp/shared-rows-inputs.json`,
`tmp/shared-rows-aggregate.log`. The CainXu canonical source changed once (39 lines of the five
spec blocks replaced by 22, every other byte and the CRLF terminators preserved,
`tmp/integrate_shared_rows.py`) and every CainXu reader was refreshed against it
(`tmp/shared-refresh-build.log`). Current canonical SHA-256: `cefc9cc8d5b2460da8c1dfe23318ca8fb52a63b20934c405b718d07d1220d61f`. No `.qppm`,
`.sysprog`, compiler, grammar or circuit-body change was made; the CainXu `.qppm` still carries
the previous text of these rows and is another owner's task.

## What changed in the source, and why

- The five rows were inserted on 2026-09-12 as `∀α` (coherent) rows copied from the shared
  GE2021 file. They are now stated at basis inputs — `∀ x < 2^n . ∀ y < 2^n .` for the two
  Cuccaro halves, `∀ f < 2 . ∀ x < 2^bits .` for `ctrlAddConst`, `∀ x < 2^bits . ∀ y < 2^bits .`
  for the two multiply-accumulates — with the same `requires`, the same bands and the same
  words (`x ⊕ y`, `geAdderMiddle(n, x, y)`, `bit(y, 0)`, `(x+f*cst)%2^bits`, `(y+cst*x)%2^bits`,
  `(y+cst*(x%2^low))%2^bits`).
- Why: the rail composes rows through cell steps (`CellStep.seq`, `CellStep.range`,
  `CellStep.ofRow`), every one of which is `satCells`-based and applies only to basis rows; every
  sibling arithmetic row in this file (`relocAdder`, `cPrepMasked`, `mulInPlaceConst`,
  `cAddModN`, …) is a basis row; and the only consumers of these five rows are basis rows. The
  coherent statement is the linear extension of the basis one for a gate-only gadget, but the
  rail has no rule that produces it, so a coherent row here would be a row nothing could prove
  from callees or consume. This is a statement change recorded here, not a weakening of any
  probability bound; the GE2021 originals are untouched.

## Proof path

- `Semantic/RelocWords.lean`: the parsed `geAdderCarry` / `geAdderMiddle` bodies pinned and
  evaluated (`carryB`, `middleN`); the relocation of the Cuccaro MAJ/UMA chains
  (`relocate`, `majReloc_eq`, `maj_reloc_*`) tied to the maintained Cuccaro carry lemmas.
- `RelocMajRow` / `RelocUmaRow`: the parsed row's binders, guard and writers pinned; the guard
  read as a layout; the writers evaluated to cells; the lowered MAJ half proved by the
  maintained per-wire MAJ-chain lemmas (`cuccaro_maj_chain_at_*`, relabel transport), the
  lowered UMA half by reading its input as the MAJ half of the encoding and transporting the
  whole relocated adder (`relocAdder_applyNat`, `relocated_sumCorrect/addendRestored/ancRestored`).
- `RelocAdderFromHalves`: the canonical `relocAdder` row as `CellStep.seq` of the two halves'
  rows (`adder_parsedCall_via_halves`); the legacy `relocAdder_correct` is not in its closure.
- `CellFrame`: `cellStep_frame` (a callee step on a pair channel local to its own cells extends
  to riding cells) and `cellStep_congr` (cell lists compared by membership).
- `PrepMaskedRow`: the canonical `cPrepMasked` row as a `Block` from the maintained
  `specTriple` (`block_of_basis_specTriple`), bound to the parsed call (`prep_parsedCall`).
- `CtrlAddConstRow`: `ctrlAddConst` as prep ; adder ; prep, each callee row read at the
  caller's binder values (`cellStep_of_blockAt`), framed by the riding cells, respelled as the
  caller's cells; `cac_parsedCall` at fuel `G + 12`.
- `MulAccConstRow`: `mulAccConst` (`bits` trips) and `mulAccConstLow` (`low` trips) by
  `CellStep.range` over the `ctrlAddConst` row at control `srcBase + k` and constant
  `(cst·2^k) mod 2^bits`, invariant "the accumulator holds `(y + cst·(x mod 2^k)) mod 2^bits`"
  (`trip_value`, `Nat.mod_pow_succ`), the rest of the multiplicand band riding through
  `cellStep_frame`; `mac_parsedCall` / `macLow_parsedCall` at fuel `G + 14`.

## What the gates caught

- The first refresh failed at `RelocAdderFromHalves`: `#chain_gate adder_parsedCall_via_halves`
  rejected because the two half steps cited the `BlockAt` twins (`blockAt_maj`, `blockAt_uma`)
  rather than the rows' `Block` theorems, so the adder row did not rest on the half rows. The
  half steps and `CtrlAddConstRow.adder_step` now instantiate `block_maj` / `block_uma` /
  `adder_block` (binders, guard from the layout, cells), and the gates accept. This is the
  consumption criterion doing its job: a twin proved from the same lowered gate is not the row.

## Boundary, stated exactly

- `mulInPlaceConst` and `mulFromLowConst` (basis rows) are still proved by the inlined driver
  (`mulInPlaceConst_correct`, `mulFromLowConst_correct`), not from `mulAccConst` +
  `accYSwapG` + `mulAccConst`. The obstacle is the middle call: `accYSwapG` (and its callee
  `cxCascade`, shared statement-identically with Gidney2025) is a coherent `∀α` row, and the
  rail has no rule that reads a coherent callee at a basis input. Such a bridge needs the input
  to be a unit-trace state (a coherent `BlockAt` asserts marginal EQUALITY with the pure
  Σ-state), while `CellStep` quantifies over every matrix supported on the cells. The bridge
  that meets the two exactly at the basis state — `QParamSpec/Hoare/CoherentToBasis.lean`,
  `cellStep_of_coherent_blockAt`: a coherent `BlockAt` on a pair channel, read at the indicator
  amplitude `1_{z0}`, gives the cell step `W(z0) → W'(z0)` — compiles as of this checkpoint but
  is NOT yet registered in the aggregate, gated, or consumed by any row.
- The GE2021 originals of the five rows remain coherent and unproved.
- CainXu2026 missing rows: `cxMultiplication`, `cxIQFTRead`, `cxMultiplyAdd`, `cxLaAt`,
  `unaryQROMSegCoh`, `cxUnlookup`, `cxPhaseFixup` — the measuring lookup/multiplication lane.
- Gidney2025 missing rows remain 4 (`gUnloop3` wrappers); GE2021 0. The coherent readout
  instrument contract, `gQftMeasure`, complete recursive coverage/use for all three papers and
  the Gidney outcome remain open.
