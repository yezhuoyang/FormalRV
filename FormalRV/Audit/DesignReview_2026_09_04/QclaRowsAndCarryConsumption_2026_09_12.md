# The carry-lookahead callee rows and the carry rows that consume them (2026-09-12)

**Fourteen CainXu2026 source rows were added to the canonical `.prog` (nine carry-lookahead
callee rows and the five shared-copy arithmetic rows), the nine callee rows are proved on the
actual lowered gadget bodies, and the parsed `qclaCarry` / `qclaCarryInv` rows are now proved
BY those rows — level rows consumed by rounds rows, rounds rows consumed by the carry rows —
instead of by the earlier inlined per-level derivation.** The CainXu chain leaf
`HoareLeaves.carry_parsedCall` cites the new proof; the inlined `qclaCarry_correct` is no
longer in its closure (`tmp/qcla-consumption.json`).

`Audit.Hoare` passes **4623 jobs**, exit 0, with **1198 frozen inputs** and exact import
closure matching. The modules added or edited here pass 4 clean-proof checks and 0
dependency gates. Evidence: `tmp/qcla-rows-validation.json`, `tmp/qcla-rows-inputs.json`,
`tmp/qcla-rows-aggregate.log`. The CainXu canonical source changed once (171 inserted lines,
existing bytes and CRLF terminators preserved, `tmp/integrate_qcla_rows.py`) and every CainXu
reader was refreshed against it (`tmp/qcla-refresh-build.log`). Current canonical SHA-256:
`11a50015d92f2461c2c7d03de66d64ebb7cbcbfa4bafa8a9d2def60e8e5b0b5a`. No `.qppm`, `.sysprog`, compiler, grammar or circuit-body change was made; the
CainXu `.qppm` still lacks the fourteen rows and is another owner's task.

## What changed in the source

- Defines `pAnd`, `pTreeBit`, `pTreeWord`, `pRoundsWord`, `gBlock`, `lowPow`, `gTreeBit`,
  `gTreeWord`, `cTreeBit`, `cTreeWord`, `geAdderCarry`, `geAdderMiddle`: the ancilla words of
  the propagate tree after `L` levels, the generate tree after `L` levels, and the carry word
  once every level `≥ s` has run. `pRoundsWord(lg, n, p) = if lg = 0 then 0 else
  pTreeWord(lg-1, n, p)` keeps the rounds rows total at `lg = 0`.
- Rows `qclaPLevel`, `qclaGLevel`, `qclaCLevel` (one level, both directions selected by a
  binder `b < 2`), `qclaPRounds`/`qclaPRoundsInv` (`|0⟩ ↔ pRoundsWord(lg)`),
  `qclaGRounds`/`qclaGRoundsInv` (`|2g⟩ ↔ gTreeWord(lg)`), `qclaCRounds`/`qclaCRoundsInv`
  (`cTreeWord(lg) ↔ cTreeWord(0)`), each with the wire-disjointness and register guards its
  gadget needs. The five shared-copy rows (`mulAccConst`, `mulAccConstLow`, `ctrlAddConst`,
  `relocMajChain`, `relocUmaChainRev`) carry the shared file's text and are NOT yet proved for
  the CainXu copies.
- The checked inventory keeps 50 reachable CainXu gadgets and drops the missing rows from 21
  to 7 (`RecursiveContractCoverage.json`; previous file `QclaRowsLegacyInventory_2026_09_12.json`).

## Proof path

- `Semantic/QclaTreeWords.lean`, `QclaTreeWordsGC.lean`: the parsed define bodies pinned, and
  evaluated at sufficient fuel to Lean words (`pTreeWordN`, `gTreeWordN`, `cTreeWordN`).
- `QclaPLevelRow` / `QclaGLevelRow` / `QclaCLevelRow`: the parsed row's binders, guard and two
  writers pinned; the guard read as a layout; the writers evaluated to cells; the actual call
  lowered to the maintained level gate; `Block` through `blockAt_of_basis_meets` — the forward
  direction from the maintained per-level value lemmas, the backward direction from the
  maintained involution applied to a state whose ancilla band is replaced.
- `QclaPRoundsRow` / `QclaGCRoundsRow`: each loop trip is the level row instantiated at its
  binders with the parsed guard discharged from the layout (`*requires_of_layout`), read as a
  cell step (`cellStep_of_blockAt`); the ascending loops compose by `CellStep.range` on the
  fold the lowering produces, the descending loops by the new `CellStep.downGate` twin.
- `QclaCarryRows`: the carry gate is the sequence of the four rounds gates; the two-band
  propagate rounds ride the `qz` band through `CellStep.ofRow` with the basis action read off
  the rounds cell step (`cellStep_meets`); the seams are `gTreeWord(0) = 2g`,
  `cTreeWord(lg) = gTreeWord(lg)` under `n < 2·2^lg`, and `cTreeWord(0)` is the carry word the
  carry row states. `HoareLeaves.carry_parsedCall` now returns this proof.

## Boundary, stated exactly

- The five shared-copy rows are stated for the CainXu copies but have no implementation
  theorem yet (the GE2021 originals have none either).
- CainXu2026 missing rows: `cxMultiplication`, `cxIQFTRead`, `cxMultiplyAdd`, `cxLaAt`,
  `unaryQROMSegCoh`, `cxUnlookup`, `cxPhaseFixup` — the measuring lookup/multiplication lane.
- Gidney2025 missing rows remain 4 (`gUnloop3` wrappers); GE2021 0. The coherent readout
  instrument contract, `gQftMeasure`, complete recursive coverage/use for all three papers and
  the Gidney outcome remain open.
