import FormalRV.Audit.CainXu2026.Semantic.ChainRunway
import FormalRV.Verifier.DepGate

/-!
# `ChainTwinsGate` — CX-1…CX-4, **THE TWINS**, GATED

`ChainQclaGate` / `ChainInPlaceGate` / `ChainPieceGate` / `ChainRunwayGate` gate the four
`_from_chain` OBLIGATIONS.  They left a hole: the thing a caller actually writes is never the
`_from_chain` obligation, it is the statement-identical `_correct_via_chain` TWIN — the theorem
whose signature is byte-for-byte the legacy row's, so that switching a caller from the legacy
route to the chained one is a one-argument edit.  Until this file, all four twins were UNGATED:
`scripts/check_chain_rules_enforced.py` listed them by name as "links nobody has asked whether
they really chain".  An ungated twin is the hole a caller falls through — it may be the chained
proof, or it may be `exact qclaInPlace_correct …` wearing a `_via_chain` name, and `#verify_clean`
cannot tell the two apart.

This file asks the dependency question of the four twins directly.  Each gate below was found with
`#deps_of <twin> on [<61 candidates>]` — the union of all four partner gates' positive and negative
lists — and then PINNED.  Nothing here was copied blind; the twins turn out to carry their
partners' lists exactly, plus their own `_from_chain` root.

## What each gate asserts

* **positively** — the twin's transitive constant closure contains (i) every `spec { … }` block
  parsed out of `80_CainXu2026.prog` that the chain reads, at EVERY level it reaches, so that
  rewriting any of those `ensures` texts breaks the twin; (ii) the callee ROWS, and at every level
  above CX-1 the callee's own `_via_chain` twin rather than the legacy row, which is what carries
  the ladder downward; (iii) the shared composition rules from `QParamSpec.CallFrame`, so the twin
  goes THROUGH the rail rather than around it; and (iv) its own `_from_chain` obligation, which is
  the mechanical content of "the twin is the chained proof re-typed, not a second proof".
* **negatively** — the legacy whole-gate route it replaces, and every fact that route reads its
  answer off.

## Why each avoided name is in its list — load-bearing, not decoration

* `qclaComputeInv_correct`, `qclaInPlace_correct`, `qclaPieceAddC_correct`,
  `qclaRunwayAddC_correct` — the four LEGACY rows.  Each is the theorem its twin exists to
  replace, and each is still in scope and still provable; a twin that reached one would be
  laundering the legacy proof under a chained name.
* `computeGate_action` / `computeInv_cancels` — §38/§39 of `QclaCarry`: what the WHOLE
  `computeInv` gate does to one encoded state.  This is the composite cancellation the legacy CX-1
  reads its answer off, and it is exactly the bypass that lets a caller's row hold without any
  callee's `ensures` being true.
* `inPlaceGate_action` — the same shortcut one level up: the whole adder's action on one basis
  vector, with no callee row consulted.
* `inPlaceGate_id_on_zero` + `ascGate_only_trip` — the LOOP shortcut.  Legacy CX-4 collapses the
  runway to its `p`-th trip because every other trip runs on an all-zero block; `CellStep.range`
  in the chained route must handle all `cnt` trips instead.
* `qclaInPlace_lower` — the legacy row's lowering equation, its route into the circuit.
* `sorryAx` — belt and braces beside `#verify_clean`.

## Two families of names that are NOT negatives, and must not be

* `carryGate_action` / `carryInv_cancels` are CITED by three of the four twins and must be: they
  sit inside `qclaCarry_correct` / `qclaCarryInv_correct`, which are LEAF ROWS of these chains.
  Forbidding a leaf's content would be a wrong gate, so §5 records that the gates can tell the
  difference — asked to avoid them, they REJECT.
* `inPlaceGate_wellTyped` / `computeInvGate_wellTyped` / `carryGate_wellTyped` are CITED from CX-2
  upward and must be: they are the STRUCTURAL input `IsPairChannel.gateCom` demands (this circuit
  is a channel), not a semantic answer.  `inPlaceGate_wellTyped` is a positive above CX-2 and a
  negative nowhere; what is forbidden alongside it is `inPlaceGate_action`, the SEMANTIC fact
  about the same gate.  §5 pins that distinction too.

⚠ Two names swap sides as the ladder climbs, and that is correct, not sloppy:
`computeInvGate_wellTyped` is AVOIDED by the CX-1 twin (CX-1 builds its channels per stage) and
CITED by CX-2 upward; `inPlaceGate_local` is AVOIDED by the CX-2 twin (which builds the eight
per-stage `hpair`s itself) and CITED by CX-3 upward (which calls the adder as one windowed cell).
The two partner gates already disagreed about these, for the same reason.

⚠ Every negative must stay IN SCOPE, so a rename cannot make it silently vacuous.  `ChainRunway`
transitively imports `QclaCarry`, `QclaPiece`, `QclaRunway` and `Basis.Rail`, which is what brings
the seven legacy names and `ascGate_only_trip` here.  Do not trim the import.

⚠ THIS MODULE IS NOT YET REACHABLE FROM `FormalRV.lean`.  The lakefile has no glob, and the four
partner gates are registered by `FormalRV/Audit/CainXu2026/SemanticProof.lean`; this session was
not permitted to edit that file.  Until a line
`import FormalRV.Audit.CainXu2026.Semantic.ChainTwinsGate` is added there, `lake build` does not
run these gates.  It was validated standalone with
`lake env lean -M 8000 --tstack 60000 FormalRV/Audit/CainXu2026/Semantic/ChainTwinsGate.lean`
(exit 0).

Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.CainXu2026.Semantic.ChainTwinsGate`
-/

/-! ## §1  CX-1's TWIN — `qclaComputeInv_correct_via_chain`

Partner: `ChainQclaGate` (15 / 5) on `qclaComputeInv_from_chain`.  This gate is 17 / 5: the twin's
closure is 20146 constants and carries the partner's lists plus the `_from_chain` root itself.

⚠ This twin does NOT cite `cxSumInReq` / `cxNotBReq` / `qclaCarry_correct`, and that is right, not
a gap: those are CX-2's callees, one level ABOVE CX-1.  A chain gate is downward-closed — §5 pins
that as a rejection rather than leaving it to prose. -/

#chain_gate FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain
  cites [
    -- the four parsed blocks the chain reads (edit any `.prog` text ==> the twin breaks)
    FormalRV.Audit.CainXu2026.SemanticProof.cxComputeInvReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxCarryInvReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitPReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq,
    -- the three callee rows, as rows
    FormalRV.Audit.CainXu2026.SemanticProof.qclaCarryInv_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInitP_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInitG_correct,
    -- ⭐ the obligation the twin re-types: the twin IS the chained proof, not a second one
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_from_chain,
    -- the window that lets the caller's fourth band ride, and the arithmetic join
    FormalRV.Audit.CainXu2026.SemanticProof.carryInvGate_local,
    FormalRV.Audit.CainXu2026.SemanticProof.bitWord_cPG_cmp,
    -- the composition rules the links go through
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofRow,
    FormalRV.QParamSpec.CallFrame.CellStep.seq,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn,
    -- the bridge between the two shapes a lowered `for` is written in
    FormalRV.QParamSpec.CallFrame.gateCom_cxLevel_eq_foldl,
    FormalRV.QParamSpec.CallFrame.gateCom_ccxLevel_eq_foldl]
  avoids [
    -- the legacy row this twin replaces, and the composite-gate facts it reads its answer off
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.computeInv_cancels,
    FormalRV.Audit.CainXu2026.SemanticProof.computeGate_action,
    FormalRV.Audit.CainXu2026.SemanticProof.computeInvGate_wellTyped,
    sorryAx]

/-! ## §2  CX-2's TWIN — `qclaInPlace_correct_via_chain`

Partner: `ChainInPlaceGate` (27 / 9) on `qclaInPlace_from_chain`.  This gate is 28 / 9 — the
partner's 27 positives plus `qclaInPlace_from_chain`.  Closure 20562 constants.

⭐ Stage 7 is CX-1's TWIN, so `qclaComputeInv_correct_via_chain` and `qclaComputeInv_from_chain`
are both positives here while `qclaComputeInv_correct` is a negative: the ladder reaches CX-1's
parsed blocks THROUGH the chained route, never through the legacy one. -/

#chain_gate FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct_via_chain
  cites [
    -- the seven parsed blocks the chain reads
    FormalRV.Audit.CainXu2026.SemanticProof.cxInPlaceReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitPReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxCarryReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxSumInReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxNotBReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxComputeInvReq,
    -- the five leaf rows, as rows
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInitG_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInitP_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaCarry_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaSumIn_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaNotB_correct,
    -- ⭐ stage 7 is CX-1's CHAINED twin, and its obligation under it
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_from_chain,
    -- ⭐ the obligation this twin re-types
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_from_chain,
    -- the two windows that let bands ride
    FormalRV.Audit.CainXu2026.SemanticProof.carryGate_local,
    FormalRV.Audit.CainXu2026.SemanticProof.computeInvGate_local,
    -- the composition rules the links go through
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofRow,
    FormalRV.QParamSpec.CallFrame.CellStep.seq,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn,
    FormalRV.QParamSpec.CallFrame.WindowLocal.mono,
    -- the bridge between the two shapes a lowered `for` is written in
    FormalRV.QParamSpec.CallFrame.gateCom_ccxLevel_eq_foldl,
    FormalRV.QParamSpec.CallFrame.gateCom_cxLevel_eq_foldl,
    FormalRV.QParamSpec.CallFrame.gateCom_xLevel_eq_foldl,
    -- the two arithmetic joins CX-2 spends
    FormalRV.QParamSpec.BasisCarryTree.cPG_eq_carryAtB_below,
    FormalRV.QParamSpec.BasisCarryTree.carryAtB_congr_of_compl_sum]
  avoids [
    -- the legacy whole-gate route and everything it reads its answer off
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_lower,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_action,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_local,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_wellTyped,
    -- and CX-1's legacy row, which stage 7 must NOT reach
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.computeInv_cancels,
    FormalRV.Audit.CainXu2026.SemanticProof.computeGate_action,
    sorryAx]

/-! ## §3  CX-3's TWIN — `qclaPieceAddC_correct_via_chain`

Partner: `ChainPieceGate` (16 / 4) on `qclaPieceAddC_from_chain`.  This gate is 17 / 4.  Closure
20658 constants.

⚠ `inPlaceGate_local` is a POSITIVE here and a NEGATIVE in §2.  CX-3 calls the adder as ONE
windowed cell, so it needs the adder's window; CX-2 is INSIDE the adder and builds its eight
per-stage channels itself, so reaching the whole-adder window there would be a leak.  Likewise
`inPlaceGate_wellTyped` is cited here — structurally, as the channel input — while
`inPlaceGate_action`, the SEMANTIC whole-gate fact, stays forbidden. -/

#chain_gate FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct_via_chain
  cites [
    -- the two parsed blocks at this level
    FormalRV.Audit.CainXu2026.SemanticProof.cxPieceAddCReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInPlaceReq,
    -- ⭐ the callee row is CX-2's CHAINED twin, never the legacy `qclaInPlace_correct`
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct_via_chain,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_from_chain,
    -- ...and CX-1's twin under that
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain,
    -- ⭐ the obligation this twin re-types
    FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_from_chain,
    -- the six blocks BELOW the callee, now inside this closure: edit ANY of their
    -- `spec { … }` text in `80_CainXu2026.prog` and CX-3's twin breaks
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitPReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxCarryReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxSumInReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxNotBReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxComputeInvReq,
    -- the callee's window, and the composition rules
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_local,
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofRow,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn]
  avoids [
    FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct,
    -- ⭐ the legacy LEAF is not reached either: CX-3 takes CX-2's twin, so the whole-gate
    -- route `qclaInPlace_correct` / `inPlaceGate_action` is outside this closure
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_action,
    sorryAx]

/-! ## §4  CX-4's TWIN — `qclaRunwayAddC_correct_via_chain`

Partner: `ChainRunwayGate` (23 / 6) on `qclaRunwayAddC_from_chain`.  This gate is 24 / 7 — one
extra negative, `qclaPieceAddC_correct`, which the partner also forbids.  Closure 20779 constants,
the largest of the four, and the one a downstream caller of the runway adder would actually cite.

⚠ `inPlaceGate_id_on_zero` and `ascGate_only_trip` are the LOOP shortcut and both stay forbidden:
the legacy row collapses `cnt` trips to the `p`-th because every other trip runs on an all-zero
block.  The chained route pays for all of them through `CellStep.range` + `CellStep.ofFrame`, both
of which are positives here. -/

#chain_gate FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_correct_via_chain
  cites [
    -- the parsed blocks the chain reads, at every level it reaches
    FormalRV.Audit.CainXu2026.SemanticProof.cxRunwayAddCReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxPieceAddCReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInPlaceReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxSumInReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxNotBReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxComputeInvReq,
    -- CX-3, as the link — the CHAINED twin and its obligation, not the legacy row
    FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct_via_chain,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_from_chain,
    -- the twins under it: CX-2's, and CX-1's under that
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct_via_chain,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain,
    -- ⭐ the obligation this twin re-types
    FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_from_chain,
    -- the window each trip is local to
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_local,
    -- the runway's block arithmetic — cross-piece disjointness and the piece count
    FormalRV.Audit.CainXu2026.SemanticProof.block_disjoint,
    FormalRV.Audit.CainXu2026.SemanticProof.block_fits,
    FormalRV.Audit.CainXu2026.SemanticProof.cx_pieceCount_value,
    -- the composition rules the link goes through
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofRow,
    FormalRV.QParamSpec.CallFrame.CellStep.ofFrame,
    FormalRV.QParamSpec.CallFrame.CellStep.range,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn,
    FormalRV.QParamSpec.CallFrame.WindowLocal.mono,
    -- the bridge between the two shapes a lowered `for` is written in
    FormalRV.QParamSpec.CallFrame.gateCom_ascGate_eq_foldl]
  avoids [
    -- the legacy whole-loop route, and the two facts it reads its answer off
    FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_id_on_zero,
    FormalRV.QParamSpec.BasisRail.ascGate_only_trip,
    -- and the legacy leaf, which CX-3's switch to CX-2's twin removed from the closure
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_action,
    sorryAx]

/-! ## §5  the four gates are NOT vacuous

A negative list is only meaningful if the gate would notice the name being there.  Each self-test
below asks a gate to forbid something it genuinely DOES cite, and records that it REJECTS.

`carryInv_cancels` / `carryGate_action` are the content of the LEAF rows `qclaCarryInv_correct` /
`qclaCarry_correct`; `inPlaceGate_wellTyped` is the STRUCTURAL channel input CX-3 feeds
`IsPairChannel.gateCom`.  All three are legitimately inside these closures, and forbidding them
would be a wrong gate — which is exactly why they are absent from §1–§4's `avoids` lists. -/

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain
  cites []
  avoids [FormalRV.Audit.CainXu2026.SemanticProof.carryInv_cancels]

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct_via_chain
  cites []
  avoids [FormalRV.Audit.CainXu2026.SemanticProof.carryGate_action]

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct_via_chain
  cites []
  avoids [FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_wellTyped]

/-! ⚠ And the gate sees a MISSING citation as well as a leak.  CX-1's twin is downward-closed, so
asking it to cite CX-2's parsed blocks REJECTS — that is the shape of the failure a re-proof
wearing a `_via_chain` name would produce, and the reason §1's positive list stops where it does
rather than listing all ten `cx*Req` blocks. -/

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain
  cites [
    FormalRV.Audit.CainXu2026.SemanticProof.cxSumInReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxNotBReq]
  avoids []

/-! ## §6  the legacy routes the four twins replace, as facts of the build

★★★★★★ Each legacy row is REFUSED by the gate that asks it to cite its own callee's parsed spec
block.  Rewrite that block's `ensures` in `80_CainXu2026.prog` and the legacy theorem still goes
through — the twin above it does not.  That asymmetry is the entire content of this lane, and
these four lines are where it is build-checked NEXT TO the twins that fix it. -/

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct
  cites [FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq]
  avoids []

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct
  cites [
    FormalRV.Audit.CainXu2026.SemanticProof.cxSumInReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxNotBReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq]
  avoids []

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct
  cites [FormalRV.Audit.CainXu2026.SemanticProof.cxInPlaceReq]
  avoids []

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_correct
  cites [FormalRV.Audit.CainXu2026.SemanticProof.cxPieceAddCReq]
  avoids []

/-! ## §7  ANTI-DRIFT — the twins really are statement-identical

⚠ A `#chain_gate` is a necessary condition, not a proof of relevance: a theorem can cite a row and
use it in a dead branch.  What makes the citation load-bearing is the twin discipline — SAME
statement as the legacy row, ONE `hstep` swapped — and until now only CX-4 had that discipline
mechanically checked (`qclaRunwayAddC_via_chain_matches_legacy`, `ChainRunway` §6).

`@f = @g` only ELABORATES when `f` and `g` have the same type, so each line below is a
build-checked assertion of statement-identity for one twin.  Rename a binder, weaken a hypothesis,
add one, or change the `specTriple` fuel, and this file stops compiling.  These are the three that
were missing. -/

namespace FormalRV.Audit.CainXu2026.SemanticProof

/-- CX-1's twin has `qclaComputeInv_correct`'s type, hypothesis for hypothesis. -/
theorem qclaComputeInv_via_chain_matches_legacy :
    (@qclaComputeInv_correct_via_chain = @qclaComputeInv_correct) → True :=
  fun _ => trivial

/-- CX-2's twin has `qclaInPlace_correct`'s type, hypothesis for hypothesis — NO extra hypothesis
was needed, because the eight callees' `requires` are all entailed by the caller's. -/
theorem qclaInPlace_via_chain_matches_legacy :
    (@qclaInPlace_correct_via_chain = @qclaInPlace_correct) → True :=
  fun _ => trivial

/-- CX-3's twin has `qclaPieceAddC_correct`'s type, hypothesis for hypothesis. -/
theorem qclaPieceAddC_via_chain_matches_legacy :
    (@qclaPieceAddC_correct_via_chain = @qclaPieceAddC_correct) → True :=
  fun _ => trivial

end FormalRV.Audit.CainXu2026.SemanticProof

#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_via_chain_matches_legacy
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_via_chain_matches_legacy
#verify_clean FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_via_chain_matches_legacy
