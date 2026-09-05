import FormalRV.Audit.GidneyEkera2021.Semantic.ChainUnlookup
import FormalRV.Verifier.DepGate

/-!
# `ChainUnlookupGate` — GE2021's MEASUREMENT-BASED UNCOMPUTATION LINK, GATED

`#verify_clean` says `ge2021Unlookup_from_chain` is proved.  This file says the thing
`#verify_clean` cannot: **what it is proved FROM** — that its transitive constant closure contains
`60_GE2021.prog`'s own parsed blocks `geUnlookupReq` (the caller), `gePPReq`, `geUppReq`,
`gePPRelReq` (the three distinct callees), the three callee ROWS `powerProduct_correct`,
`ge2021UnlookPhaseup_correct`, `ppr_correct`, and the measuring composition rail
(`specTriple_meets_mx`, `specTriple_of_mxStep`, `MxStep.seq`, `MxStep.pureSeq`), so that editing any
of those four `spec { … }` texts turns the row RED rather than leaving it silently about something
else.

This is the first link in the tree that crosses MEASUREMENT-BASED UNCOMPUTATION: two of the five
statements are unitary (`powerProduct` twice) and three MEASURE (`ge2021UnlookPhaseup`,
`powerProductRelease` twice).  §2 gates each callee consumption SEPARATELY, and each of those three
gates AVOIDS the other two callees' blocks and rows — so the gate does not merely say "all four
blocks are somewhere in one big closure", it says WHICH link reads WHICH block.

The lists were FOUND with `#deps_of` and then PINNED — do not shorten them.  Every name, positive
and negative, must resolve (the gate calls `realizeGlobalConstNoOverloadWithInfo` on each), so a
rename cannot make an entry silently vacuous.

## The low-half domain premise is now stated by the source

`ge2021Unlookup_from_chain` still carries `hkL : 0 < wv / 2` explicitly. The current
`ge2021Unlookup` and `gLaRunwayAt` source specs already require `1 < w`, excluding the
historical `w = 1` call to `powerProduct(0)`. `HoareGeometry` extracts that exact source
clause and proves positivity of the low half. The remaining task is to discharge this
callee-domain premise when binding the actual caller; it is no longer a missing source
condition. The body-lowering and coherent composition limitations below remain separate.
## ⚠ WHAT THIS GATE DOES **NOT** CLAIM — read §4 before quoting it

Three things are measured to be OUTSIDE the closure, and §4 pins each as a fact of the build rather
than hiding it:

* the caller's own body is never elaborated.  `ge2021Unlookup_from_chain` is stated about
  `unlCom`, a `Com.useq` chain assembled by hand in `ChainUnlookup.lean` §8a; nothing in its
  closure says that `unlCom` is what `60_GE2021.prog`'s `gadget ge2021Unlookup` lowers to.  The
  resource lane DOES elaborate that body (`ResourceProof.ge2021Unlookup_defines` /
  `ge2021Unlookup_elab_cost`) and neither is cited.
* `phLoop` is not shown to be what `ge2021UnlookPhaseup` lowers to at this call site
  (`upp_lower` is not cited), and
* `ppReleaseCom` is not shown to be what `powerProductRelease` lowers to
  (`ppr_body_lower` is not cited).

The `powerProduct` half does NOT have this gap: §2a cites `pp_lower`, so the two unitary calls are
consumed on the circuit the artifact's body actually elaborates to.

★ `ge2021Unlookup` has **NO prior semantic row** — before `ChainUnlookup.lean` the only theorems
about this unit were the RESOURCE column (`Resource/Chain.lean` §19:
`ge2021Unlookup_resource_is_the_parse`, `ge2021Unlookup_R_count_parsed`, …).  There is therefore no
legacy `specTriple` route to put in an `avoids` list and no legacy row for a `_via_chain` twin to be
statement-identical to: the negatives below are the SHORTCUTS the link could have taken and did not
(§1, §2, §3), and the `#chain_gate_rejects` lines in §4 record OPEN SEAMS, not superseded proofs.

## ⚠⚠ AT THE TIME OF WRITING (2026-09-04) THE FIVE `avoids [… sorryAx]` CLAUSES ARE RED, AND THE
## CAUSE IS AN OLEAN, NOT THIS LANE

Measured, on the oleans then on disk: every one of the five gates below reports
`NOT cited: []` — **all 99 / 22 / 20 / 16 / 21 positive citations are present** — and
`CITED but forbidden: [sorryAx]`, nothing else.  The `sorryAx` is inherited: `MxLC` and `Frames`
were MOVED out of `FormalRV.Examples.MeasAdder(.Spec)` into `FormalRV.QParamSpec.BasisMeasChain`
(`Basis/MeasChainBasis.lean`), and the oleans of `Audit/Gidney2025/Semantic/PPReleaseCell.lean`,
`LookupPPRow.lean` and `Audit/GidneyEkera2021/Semantic/UnlookPhaseup.lean` still carry the OLD
constant in the stored types of `MxLC_loop`, `Frames_ppAct`, `MxLC_phLoop`, `Frames_relUndoAll`, …
Using any of them is then `unknownIdentifier`, and Lean recovers with a `sorry`
(`a-failed-open-yields-an-unknown-identifier-and-lean-recovers-with-a-sorry`).  It is not this
file's doing and not `ChainUnlookup.lean`'s: `lake env lean` on `UnlookPhaseup.lean` ITSELF fails
the same way, at its line 178 (`MxLC_loop`), with `UnlookPhaseup.olean` older than its own source.
Rebuilding those three modules removes it; **do not** answer a red gate here by dropping `sorryAx`
from an `avoids` list.

Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.GidneyEkera2021.Semantic.ChainUnlookupGate`

No `sorry`, no `axiom`, no `native_decide`.
-/

/-! ## §1  THE ROW — `spec ge2021Unlookup`, from the five callee rows

`ge2021Unlookup_from_chain` = the composite command `unlCom` satisfies the PARSED block
`geUnlookupReq`.  The closure below is what a wrong `.prog` text would break: the caller's own
`assumes` / `ensures` / `binders` (`unl_assumes`, `unl_ensures`, `unl_binders`, all `rfl` against
the parse), the `define`s `halfLo` / `halfHi` read through `geDefs`, all three callees' parsed
blocks with their `rfl` pins, all three callee rows, and the measuring rail that composes them. -/

#chain_gate FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021Unlookup_from_chain
  cites [
    -- the artifact itself, bound: the gadget env, the `define`s, and the CALLER's parsed block
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUnlookupReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs,
    -- the caller's parse, pinned field by field — these `rfl`s are what a changed `spec` text
    -- breaks
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_assumes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_ensures,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_binders,
    -- …and the syntax those pins are stated against
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlPre,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlPost,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlAddrBand,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlLowBand,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlHighBand,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlBitE,
    -- the `.prog`'s own `define halfLo` / `define halfHi`, read through `geDefs`.  A renamed
    -- `define` evaluates to 0, so these lookups are load-bearing, not decoration.
    FormalRV.Audit.GidneyEkera2021.SemanticProof.halfLo_lookup,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.halfHi_lookup,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.halfLo_value,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.halfHi_value,
    -- ★ CALLEE 1 — `powerProduct` (UNITARY), its parsed block and its parse pinned
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_assumes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_ensures,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_binders,
    -- ★ CALLEE 2 — `ge2021UnlookPhaseup` (MEASURES)
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUppReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_assumes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_ensures,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_binders,
    -- ★ CALLEE 3 — `powerProductRelease` (MEASURES)
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPRelReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_assumes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_ensures,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_binders,
    -- ★★★ THE THREE CALLEE ROWS.  Every semantic claim about a sub-circuit enters HERE and
    --     nowhere else: no gadget body is re-opened inside this link.
    FormalRV.Audit.GidneyEkera2021.SemanticProof.powerProduct_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_correct,
    -- the callees' circuits and ledgers, and the lowering that ties `powerProduct`'s to its body
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_row_at,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_lower,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_MxLC_zero,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWhole_basis,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppCtxOf,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_MxLC,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pprCtxOf,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.uppCtxOf,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.MxLC_phLoop,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.phLoop,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.phAct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.posOf,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.posWire_value,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.uppPosE,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.uppBandP,
    FormalRV.Audit.Gidney2025.LookupPP.ppCom,
    FormalRV.Audit.Gidney2025.LookupPP.ppAct,
    FormalRV.Audit.Gidney2025.LookupPP.relAct,
    FormalRV.Audit.Gidney2025.LookupPP.FixesOn_ppAct,
    FormalRV.Audit.Gidney2025.LookupPP.FixesOn_relAct,
    FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom,
    FormalRV.Audit.Gidney2025.PPRelease.lamCZ,
    FormalRV.Audit.Gidney2025.PPRelease.MxLC_ppRelease,
    FormalRV.Audit.Gidney2025.PPRelease.relBandWidth,
    FormalRV.Audit.Gidney2025.PPRelease.Frames_relUndoAll,
    FormalRV.Audit.Gidney2025.PPRelease.Frames_actFold,
    FormalRV.Audit.Gidney2025.PPRelease.Frames_update_false,
    -- the three per-callee consumptions (§2) and the five-step chain (§3)
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_call_cells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_call_cells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_call_cells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_mxStep,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.meets_ofRW,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlCom,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlAct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlCells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.mem_unlCells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.bandCells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.mem_bandCells,
    -- the two windows every call is local to, and the locality facts about them
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWin,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOut,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.posOut,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOut_sub_ppWin,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWin_addr,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWin_pp,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_write,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_comp,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_id,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_actFold,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_foldl,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_ppAct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_relAct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.Frames_relAct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppAct_off,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.relAct_off,
    -- ★ THE MEASURING COMPOSITION RAIL — the rules this link goes through, and only these
    FormalRV.QParamSpec.MeasFrame.specTriple_meets_mx,
    FormalRV.QParamSpec.MeasFrame.specTriple_of_mxStep,
    FormalRV.QParamSpec.MeasFrame.MxStep.seq,
    FormalRV.QParamSpec.MeasFrame.MxStep.pureSeq,
    FormalRV.QParamSpec.MeasFrame.MxStep.weakenPost,
    FormalRV.QParamSpec.MeasFrame.MxStep.strengthenPre,
    FormalRV.QParamSpec.BasisMeasChain.MxLC,
    FormalRV.QParamSpec.BasisMeasChain.Frames,
    FormalRV.QParamSpec.BasisMeasChain.Frames_mono,
    FormalRV.QParamSpec.BasisMeasChain.Frames_fixes,
    FormalRV.QParamSpec.BasisMeasChain.Frames_comp,
    FormalRV.QParamSpec.SeqBasisWriter.cellsInd_eq_one_iff,
    FormalRV.QParamSpec.SeqBasisWriter.basisOf_eq_foldl]
  avoids [
    -- ★ THE CHEAP ROUTE: each callee has a fixed-point SATISFIABILITY witness.  A link that read a
    --   callee's behaviour off its one witness point instead of its GENERAL row would cite these,
    --   and the row would then hold only near that point.  Their absence is load-bearing.
    FormalRV.Audit.GidneyEkera2021.SemanticProof.powerProduct_is_satisfiable,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_is_satisfiable,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_is_satisfiable,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_outcomes_is_satisfiable,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_record_band_fits_at_the_witness,
    -- ★ THE WRONG RAIL: `SpecTripleCallFrame`'s PURE call rail cannot open a MEASURING callee's row
    --   (`the-outcomes-column-had-no-composition-rule`), and `specTriple_of_cellStep` cannot close
    --   a caller whose own circuit writes a record band.  Three of this caller's five statements
    --   MEASURE, so every one of these would be unsound here; their absence IS the content of the
    --   link, not decoration.
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofCall,
    FormalRV.QParamSpec.CallFrame.CellStep.ofRow,
    FormalRV.QParamSpec.CallFrame.CellStep.range,
    sorryAx]

/-! ## §2  WHICH LINK READS WHICH BLOCK — the three callee consumptions, gated separately

★★★★★★ This is the half a single whole-closure gate cannot say.  §1 shows all four parsed blocks in
one 20 000-constant closure; that alone would also hold if one callee's block were merely mentioned
in a dead branch.  Each gate below is stated on the ONE lemma that consumes ONE callee, and AVOIDS
the other two callees' blocks and rows — so `spec powerProduct`'s text reaches the chain through
`pp_call_cells` and through nothing else, and likewise for the other two. -/

/-! ### §2a  `powerProduct` — the UNITARY callee, opened at record width 0

★ the only one of the three whose circuit is tied to its `.prog` body: `pp_lower` is cited, so
`ppCom` really is what `gadget powerProduct`'s body elaborates to. -/

#chain_gate FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_call_cells
  cites [
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_assumes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_ensures,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_binders,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.powerProduct_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_row_at,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_lower,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_MxLC_zero,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWhole_basis,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppCtxOf,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.meets_ofRW,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_ppAct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWin,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOut,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOut_sub_ppWin,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs,
    FormalRV.QParamSpec.MeasFrame.specTriple_meets_mx,
    FormalRV.Audit.Gidney2025.LookupPP.ppAct,
    FormalRV.Audit.Gidney2025.LookupPP.ppCom,
    FormalRV.Audit.Gidney2025.LookupPP.FixesOn_ppAct]
  avoids [
    -- the OTHER two callees' blocks and rows: this lemma consumes `powerProduct` and nothing else
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPRelReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUppReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_correct,
    -- …and the CALLER's block: a callee consumption must not be able to see its caller's `spec`,
    -- or "the caller's post is met" could be true by construction rather than by the callee's row
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUnlookupReq,
    -- the cheap route (§1)
    FormalRV.Audit.GidneyEkera2021.SemanticProof.powerProduct_is_satisfiable,
    sorryAx]

/-! ### §2b  `powerProductRelease` — a MEASURING callee, at its own record band -/

#chain_gate FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_call_cells
  cites [
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPRelReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_assumes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_ensures,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_binders,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_MxLC,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pprCtxOf,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppUpto,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.meets_ofRW,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_relAct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWin,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOut,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs,
    FormalRV.QParamSpec.MeasFrame.specTriple_meets_mx,
    FormalRV.Audit.Gidney2025.PPRelease.MxLC_ppRelease,
    FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom,
    FormalRV.Audit.Gidney2025.PPRelease.relBandWidth,
    FormalRV.Audit.Gidney2025.PPRelease.lamCZ,
    FormalRV.Audit.Gidney2025.LookupPP.relAct,
    FormalRV.Audit.Gidney2025.LookupPP.FixesOn_relAct]
  avoids [
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUppReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.powerProduct_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUnlookupReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_is_satisfiable,
    sorryAx]

/-! ### §2c  `ge2021UnlookPhaseup` — the MEASURING phase-up loop

★ the READ window here is EMPTY (`phAct` clears every position wire whatever the input is), so the
congruence half is unconditional; it is the ROW, not the action lemma, that says the caller's
`|0⟩_q[posWire(…, i)]` is met.  That is why `ge2021UnlookPhaseup_correct` and `geUppReq` are BOTH
required below and neither can be dropped for the other. -/

#chain_gate FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_call_cells
  cites [
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUppReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_assumes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_ensures,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_binders,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.MxLC_phLoop,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.phLoop,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.phAct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.posOf,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.posOut,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.posWire_value,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.uppPosE,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.uppBandP,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.uppCtxOf,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs,
    FormalRV.QParamSpec.MeasFrame.specTriple_meets_mx]
  avoids [
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPRelReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.powerProduct_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUnlookupReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_is_satisfiable,
    sorryAx]

/-! ## §3  THE FIVE-STEP CHAIN — two `pureSeq`s, then two `seq`s across three adjacent record bands

`unl_mxStep` is the CELL half of the link, and it is deliberately blind to the caller's own `spec`:
it composes the three §2 consumptions with `MxStep.pureSeq` (the unitary prefix) and `MxStep.seq`
(across the record bands `[cb, cb+W)`, `[cb+W, cb+W+r₁)`, `[cb+W+r₁, cb+W+r₁+r₂)`).  The negative
`geUnlookupReq` below is what makes that split checkable: the caller's parsed block enters the lane
exactly ONCE, in §1, and the rule of consequence (`MxStep.weakenPost` / `MxStep.strengthenPre`) is
applied there too — never inside the chain. -/

#chain_gate FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_mxStep
  cites [
    -- all three callee consumptions, and through them all three parsed blocks and rows
    FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_call_cells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_call_cells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_call_cells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUppReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gePPRelReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.powerProduct_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_correct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021UnlookPhaseup_correct,
    -- the composite command, its composite basis action, and the cells they run on
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlCom,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlAct,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.unlCells,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.mem_unlCells,
    -- the frame facts that let each callee's untouched wires RIDE
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ppAct_off,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.relAct_off,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.Frames_relAct,
    FormalRV.QParamSpec.BasisMeasChain.Frames_comp,
    FormalRV.QParamSpec.BasisMeasChain.Frames_mono,
    FormalRV.QParamSpec.BasisMeasChain.Frames_fixes,
    -- the two composition rules, and only these two
    FormalRV.QParamSpec.MeasFrame.MxStep.seq,
    FormalRV.QParamSpec.MeasFrame.MxStep.pureSeq]
  avoids [
    -- ★ the caller's parsed block enters the lane ONCE, in §1 — not inside the chain
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geUnlookupReq,
    -- ★ …and so do the row-closer and the rule of consequence
    FormalRV.QParamSpec.MeasFrame.specTriple_of_mxStep,
    FormalRV.QParamSpec.MeasFrame.MxStep.weakenPost,
    FormalRV.QParamSpec.MeasFrame.MxStep.strengthenPre,
    sorryAx]

/-! ## §4  ⚠⚠ THE OPEN SEAMS, AS FACTS OF THE BUILD

★★★★★★ These lines are the self-test AND the honest record.  They assert that the gate has teeth —
it detects a MISSING citation and a LEAK — and simultaneously pin the measured gaps.

⚠ **They are not statements that those citations should never appear.**  When the caller's body is
lowered (`unl_lower : (elabAt geGadgets … (Circ.call "ge2021Unlookup" …)).toBaseCom … = some
unlCom`) and when the two measuring callees' circuits are tied to their bodies at this call site,
the corresponding lines below FAIL — deliberately.  That failure is the signal to delete the line
and move the name up into §1's `cites` list. -/

/-! ⚠ **THE CALLER'S BODY IS NEVER ELABORATED.**  `ge2021Unlookup_from_chain` is stated about
`unlCom`, the hand-assembled `Com.useq` chain of `ChainUnlookup.lean` §8a.  The resource lane DOES
read `gadget ge2021Unlookup`'s body out of `geGadgets`; the semantic row does not, so a body whose
five statements were reordered — or replaced — would leave this row untouched. -/
#chain_gate_rejects FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021Unlookup_from_chain
  cites [FormalRV.Audit.GidneyEkera2021.ResourceProof.ge2021Unlookup_defines]
  avoids []

#chain_gate_rejects FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021Unlookup_from_chain
  cites [FormalRV.Audit.GidneyEkera2021.ResourceProof.ge2021Unlookup_elab_cost]
  avoids []

/-! ⚠ **`phLoop` IS NOT SHOWN TO BE WHAT `ge2021UnlookPhaseup` LOWERS TO HERE.**  `upp_lower` exists
(`UnlookPhaseup.lean` §5) and is what `ge2021UnlookPhaseup_is_satisfiable` uses, but neither
`ge2021UnlookPhaseup_correct` nor this link consumes it: the row is stated directly about `phLoop`.
Contrast §2a, which DOES cite `pp_lower`. -/
#chain_gate_rejects FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021Unlookup_from_chain
  cites [FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_lower]
  avoids []

/-! ⚠ **`ppReleaseCom` IS NOT SHOWN TO BE WHAT `powerProductRelease` LOWERS TO HERE** — the same gap
in the same shape: `ppr_body_lower` exists and is not on this row's path. -/
#chain_gate_rejects FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021Unlookup_from_chain
  cites [FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_body_lower]
  avoids []

/-! the LEAK direction of the self-test: a name in BOTH lists must make the gate refuse, so §1–§3's
`avoids` clauses are demonstrably not vacuous. -/
#chain_gate_rejects FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021Unlookup_from_chain
  cites [FormalRV.Audit.GidneyEkera2021.SemanticProof.geUnlookupReq]
  avoids [FormalRV.Audit.GidneyEkera2021.SemanticProof.geUnlookupReq]

/-! ## §5  ⚠ THE `requires` COLUMN IS RESTATED IN ℕ, NOT DECODED

`ge2021Unlookup_from_chain` takes its eleven side conditions (`hslpos`, `hw0`, `hposL`, `hposH`,
`hposA`, `hab`, `hlohi`, `hdimH`, `hcb`, `hposcb`, `hband`) as ℕ propositions over the values the
`Ctx` pins, with a comment saying each is a conjunct of `geUnlookupReq.requires`.  There is no
`unl_requires` / `unl_requires_decodes` pin and no `*_correct_of_requires` twin — so nothing in the
build checks that claim (`a-requires-conjunct-restated-in-nat-is-not-the-parsed-one`).  Compare
`ChainIdealIQFTGate.lean` §4, which gates `gIdealIQFT_correct_of_requires` against
`giqft_requires` / `giqft_requires_decodes`.  Writing those two lemmas and gating them here is the
next step for this lane; it is NAMED rather than gated because the constants do not exist yet, and
the gate must never pretend to have checked something it could not name. -/
