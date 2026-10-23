/-
================================================================================
  AUDIT — VANILLA SHOR (textbook order-finding, `Shor.prog`)
================================================================================
  MOVED HERE 2026-08-31 from `FormalRV/QParamSpec/Basis/Shor/`.  This is the
  reference lane: the plain textbook Shor circuit, carried end to end so that the
  layer stack (QParam → QParamPPM → QParamQEC → QParamSys) has ONE example whose
  semantics AND resource columns are both closed, against which the paper lanes
  (`Gidney2025`, `GidneyEkera2021`, `CainXu2026`) can be read.

  ⚠⚠ THE NAMESPACES WERE **NOT** RENAMED BY THE MOVE.  Every declaration in this
  folder still lives under `FormalRV.QParamSpec.CorpusShor` (`Proof.lean`) or
  `FormalRV.QParamSpec.CorpusShorRow.*` (the row files) — ~17 files outside this
  folder cite those names.  Only `CtrlDescend.lean`, whose namespace tracked its
  path, became `FormalRV.Audit.Vanilla.CtrlDescend`.  So the MODULE path and the
  NAMESPACE disagree here on purpose; grep the namespace, not the folder.

  Contents:
    `Shor.prog`          the artifact — 25 gadgets, 26 spec blocks, program half
    `Proof.lean`            parse bindings (`prog_env` / `qparmspec_def` ×25) and the
                            gadget-level `toGate?` tower
    `WorkBandLinearity`     the work-band split every row above is stated over
    `ControlLift`           control lifting; `ControlMatrixLift` its matrix twin
    `EmbedOuterRelabel`     the `@ shift(off)` outer-relabel transport
    `SlEmbedClosure`        straight-line embed closure over the above
    `ModexpInduction`       the modular-exponentiation induction
    `ProgramRow`            the `shor` program row, reduced to one goal
    `RowClose`              CLOSES that row (`shor_correct`)
    `CtrlDescend`           `Circ`-level control-removal pre-pass toward the PPM lane

  Verify:  `lake build FormalRV.Audit.Vanilla`
-/
-- Direct imports of all ten modules (detachment-proof): `RowClose` alone would
-- already pull in eight of them, but naming each one keeps a future edit to
-- `RowClose`'s import list from silently dropping a module out of the build.
import FormalRV.Audit.Textbook.Semantic.Composition.Proof
import FormalRV.Audit.Textbook.Semantic.Composition.WorkBandLinearity
import FormalRV.Audit.Textbook.Semantic.Composition.ControlLift
import FormalRV.Audit.Textbook.Semantic.Composition.ControlMatrixLift
import FormalRV.Audit.Textbook.Semantic.Composition.EmbedOuterRelabel
import FormalRV.Audit.Textbook.Semantic.Composition.SlEmbedClosure
import FormalRV.Audit.Textbook.Semantic.Composition.ModexpInduction
import FormalRV.Audit.Textbook.Semantic.Composition.ProgramRow
import FormalRV.Audit.Textbook.Semantic.Composition.RowClose
-- ★ the row's precondition, DECODED from the parsed `requires` rather than restated in ℕ
import FormalRV.Audit.Textbook.Semantic.Contracts.RequiresDecode
-- ★ the ORBIT route to the `outcomes` column — coefficient-level, so it does not touch (G2-1)
import FormalRV.Audit.Textbook.Semantic.Readout.Outcomes.OutcomesOrbit
-- ★ the JOINT: `eventProb`'s filtered sum = `shor_bound_of_peak`'s weighted sum
import FormalRV.Audit.Textbook.Semantic.Readout.Outcomes.OutcomesClose
import FormalRV.Audit.Textbook.Semantic.Composition.CtrlDescend
-- ★ THE FIRST CHAINED ROW: majChain ⨾ umaChainRev → adder, by `SpecTriple.seqBasisWriter`
import FormalRV.Audit.Textbook.Semantic.Arithmetic.Adders.ChainAdder
-- ★ THE SECOND CHAINED ROW: prepMasked ⨾ adder ⨾ prepMasked → condAdd, by `CellStep.ofCall`
import FormalRV.Audit.Textbook.Semantic.Composition.ChainCondAdd
-- ★ THE THIRD CHAINED ROW: condAdd ⨾ compareConst ⨾ condSub ⨾ ctrlCompare ⨾ CX → cAddModN, by `CellStep.ofCallCells` with windows
import FormalRV.Audit.Textbook.Semantic.Composition.ChainCAddModN
-- ★ THE FOURTH CHAINED ROW: for w < bits: cAddModN → modMulConst, by `CellStep.range` (the loop rule on cells)
import FormalRV.Audit.Textbook.Semantic.Composition.ChainModMulConst
-- ★ THE FIFTH CHAINED ROW: modMulConst ⨾ swapAccMult ⨾ modMulConst → modMulInPlace, by `CellStep.seq` over three full-window calls (⚠ needs `N ≠ 2^j`, which the parsed `requires` does not supply)
import FormalRV.Audit.Textbook.Semantic.Composition.ChainModMulInPlace
-- ★ THE SIXTH CHAINED ROW: encodeAdapter ⨾ modMulInPlace @ shift(bits) ⨾ encodeAdapter → modMulMCP, by `CellStep.ofCallCells` with the shift arrow `Gate.applyNat_shift_at_hi` (⚠ still needs `N ≠ 2^j`)
import FormalRV.Audit.Textbook.Semantic.Composition.ChainModMulMCP
-- ★ THE SEVENTH LINK: `shor` re-fed from the CHAINED `modMulMCP` row (the bridge `mcpGateAction_from_chain` replaces the arithmetic-layer `modmult_MCP_gate_apply_encode` in the modexp induction; ⚠ carries `N ≠ 2^j` to the top)
import FormalRV.Audit.Textbook.Semantic.Composition.ChainShor
-- ★ THE EIGHTH LINK: the parsed `outcomes` column (`specOutcomesOf shShorReq`) with EVERY hypothesis discharged — `hbound`/`hw`/`hterm` of `vanillaShor_outcomes_closed` were never closed before — and the modexp underneath is the CHAINED `modMulMCP` row (⚠ carries `N ≠ 2^j`; fuel `bits+2 ≤ Fs`, `2m+7 ≤ Fs`)
import FormalRV.Audit.Textbook.Semantic.Readout.Outcomes.ChainOutcomes
-- ★ THE CHAIN GATE: `#chain_gate` on both top theorems — build FAILS if either stops citing a parsed block / a link, or starts citing a legacy bypass (`shor_correct`, `modmult_MCP_gate_apply_encode`, …)
-- ★ THE LINK GATES: `#chain_gate` on all EIGHT intermediate links (adder → condAdd → condSub →
--   cAddModN → modMulConst → modMulInPlace → modMulMCP → the `mcpGateAction` bridge), so a
--   re-route at any LEVEL — not just at the top — fails the build; plus 18 `#chain_gate_rejects`
--   lines: 15 pinning that no legacy per-row proof rests on its callee's parsed block, 1 pinning
--   the bridge's `_gate` vs `_from_chain` shape, 2 self-tests that the gate can still see a leak
