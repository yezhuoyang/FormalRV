import FormalRV.Audit.GidneyEkera2021.Semantic.ChainIdealIQFT
import FormalRV.Verifier.DepGate

/-!
# `ChainIdealIQFTGate` — GE2021's IQFT ARM, GATED

`#verify_clean` says `gIdealIQFT_from_chain` is proved.  This file says the thing `#verify_clean`
cannot: **what it is proved FROM** — that its transitive constant closure contains
`60_GE2021.prog`'s own parsed block `geIQFTReq`, the artifact bindings `geGadgets` / `geDefs`, the
lowering `giqft_lower`, and the CALLEE's circuit and action lemma (`iqrCom`, `iqrMat`, `iqrFloor`,
`iqrDepth`, `iqr_lower`, `iqr_acts`, …) — so that editing `spec gIdealIQFT`'s text, or the
`gIdealIQFT` / `gIdealIQFTRead` gadget bodies, turns the row RED rather than leaving it silently
about something else.

The lists were FOUND with `#deps_of` and then PINNED — do not shorten them.  Every name, positive
and negative, must resolve (the gate calls `realizeGlobalConstNoOverloadWithInfo` on each), so a
rename cannot make an entry silently vacuous.

## ⚠⚠ WHAT THIS GATE DOES **NOT** CLAIM — read §3 before quoting it

`gIdealIQFT`'s row is **not** chained from the callee's ROW.  §1's closure CITES the callee's
circuit and its action lemma `iqr_acts`, and AVOIDS the callee's parsed block `geIQRReq` and its
row `gIdealIQFTRead_correct`.  That is measured, not asserted, and §3 pins it as a fact of the
build.  Two independent obstructions force it (both recorded in `ChainIdealIQFT.lean`'s header):

* `Assertion.toVec` PINS every wire an `assumes` does not name to `|0⟩`, and at trip `m` the wires
  `[expWire+(m+1)*wExp, expWire+numMults*wExp)` still hold the untransformed high bits of `e` — so
  the callee's row does not describe the state the loop is actually in
  (`the-spec-language-has-no-frame-rule`);
* `specTriple`'s ket arm is `satisfiesKetStab`, an equality only AFTER `forgetRest`, so a row
  yields no vector equation to feed `SpecTriple.loopChain`'s exact `hstep`.

§2 is where the callee's parsed block and row DO enter: `gIdealIQFT_trip_is_the_callee_row` welds
every trip of the caller's parsed loop to `geIQRReq` + `gIdealIQFTRead_correct`.  So the two halves
of the link are gated separately and honestly: §1 pins "the caller's circuit IS the callee's
circuits", §2 pins "each of those circuits satisfies the callee's PARSED block", and §3 pins the
seam between them that is still open.

★ `gIdealIQFT` has **NO prior semantic row** — before `ChainIdealIQFT.lean` the only theorems about
this unit were the RESOURCE column (`Resource/Loops.lean`: `gIdealIQFT_resource_is_the_parse`,
`gIdealIQFT_R_count_parsed`, …).  There is therefore no legacy `specTriple` route to put in an
`avoids` list, and no legacy row for a `_via_chain` twin to be statement-identical to: the positive
gates below are purely positive, and the `#chain_gate_rejects` lines in §3 record the OPEN SEAM
rather than a superseded proof.  (The hand-written backbone predicate
`GE2021SpecBackbone.Stage5_ReadCertified`, discharged at the shipped stage instance by
`ProgramAdapters.GE2021.IdealQFT.BlockComposition.shipped_idealRead_certified`, is about a
hand-built `Circ`, not about this `.prog` gadget, and its module is not in this file's import
closure — it is named here rather than listed, so the gate cannot pretend to have checked it.)

Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.GidneyEkera2021.Semantic.ChainIdealIQFTGate`

No `sorry`, no `axiom`, no `native_decide`.
-/

/-! ## §1  THE TOP LINK — `gIdealIQFT`'s row at the program's own call

`gIdealIQFT_from_chain` = the parsed `.call` lowers to `C`, AND `C` satisfies `geIQFTReq`.  The
closure below is what a wrong `.prog` text would break. -/

#chain_gate FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_from_chain
  cites [
    -- the artifact itself, bound: the gadget env, the `define`s, and the caller's parsed block
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geIQFTReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs,
    -- the parse, pinned field by field — these `rfl`s are what a changed `spec` text breaks
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_assumes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_ensures,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_binders,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_post_not_writer,
    -- …and the syntax those pins are stated against
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftPreKet,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftPostKet,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftCOEF,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftBandFull,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftBandLow,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftBandHigh,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftNT,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftNB,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftHI,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftMID,
    -- the band arithmetic: the `q:` bands of the block, evaluated at the caller's parameters
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_full,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_low,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_high,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_NT,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_NB,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_HI,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_MID,
    -- THE LOWERING: the parsed `for` over the parsed `.call` IS `giqftCom`
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_lower,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_body_subst,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftCom,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftMat,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.c_eval_giqftCom,
    -- ★ THE CALLEE'S OWN CIRCUIT AND LOWERING — every trip is produced by `gIdealIQFTRead`'s file,
    --   never by re-opening its body here
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_lower,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_body_subst,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_rung_lower,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_stage_lower,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrCom,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrMat,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrFloor,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrDepth,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrFloor_le,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.c_eval_iqrCom,
    -- ★ …and the CALLEE'S OWN ACTION LEMMA, which is the semantic content of every trip
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_acts,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_ladder_acts,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_writeBits_splice,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_writeBits_eq_bandOverW,
    -- the `.prog`'s own `define rev` chain, read through `geDefs` (a renamed `rev` evaluates to 0)
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_rev_lookup,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_rev_value,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.ge_revBitsN_foldl,
    -- the mathematics of THIS link: the trips splice into two ladders, and the ladders act
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_mat_splits,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_ascMat_chunk,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_phase1,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_phase2,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_acts,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_ladder_acts,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_writes_comm,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_pre_split,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_bket_swap,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_iqrMat_zero,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_COEF,
    -- the row, and the rail rule it goes through
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_correct,
    FormalRV.QParamSpec.BasisRail.specTriple_of_conjugation]
  avoids [sorryAx]

/-! ## §2  THE CALLEE'S PARSED BLOCK AND ROW, CITED

★★★★★★ This is the half of the link that DOES rest on `spec gIdealIQFTRead`.  Every trip of the
caller's parsed loop lowers to the circuit `gIdealIQFTRead_correct` is stated about, and that
circuit satisfies the callee's PARSED block `geIQRReq` — so rewriting `spec gIdealIQFTRead`'s
`assumes` / `ensures` / `binders` breaks this theorem at the CLOSURE level, not merely because the
file happens to import the callee's module. -/

#chain_gate FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_trip_is_the_callee_row
  cites [
    -- the callee's parsed block, and its parse pinned field by field
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geIQRReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_binders,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_assumes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_ensures,
    -- the callee's ROW
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_correct,
    -- …about the circuit the CALLER's own parsed call lowers to
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_lower,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrCom,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrMat,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrFloor,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqrDepth,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.iqr_acts,
    -- the artifact, bound
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geDefs]
  avoids [sorryAx]

/-! ## §3  ⚠⚠ THE OPEN SEAM, AS A FACT OF THE BUILD

★★★★★★ These two lines are the self-test AND the honest record.  They assert that the gate has
teeth — it detects a MISSING citation — and simultaneously pin the measured gap: the top row does
NOT rest on the callee's parsed block, and the row under it does not rest on the callee's row.

⚠ **These are not statements that it should not.**  When the missing frame rule
(`{P} C {Q} ⊢ {P * R} C {Q * R}` with `footprint C # wires R`, plus a vector-level reading of a
pure-unitary row) lands and `gIdealIQFT_correct` is rebuilt FROM `gIdealIQFTRead_correct`, these
two lines FAIL — deliberately.  That failure is the signal to delete §3 and move
`geIQRReq` / `gIdealIQFTRead_correct` up into §1's `cites` list. -/

#chain_gate_rejects FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_from_chain
  cites [FormalRV.Audit.GidneyEkera2021.SemanticProof.geIQRReq]
  avoids []

#chain_gate_rejects FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_correct
  cites [FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFTRead_correct]
  avoids []

/-! ## §4  THE `requires` COLUMN IS DECODED, NOT RESTATED

⚠ `a-requires-conjunct-restated-in-nat-is-not-the-parsed-one`: a row whose side conditions are a ℕ
paraphrase is not about the artifact.  `gIdealIQFT_correct_of_requires` holds at every point
`geIQFTReq.requires` admits, and this gate pins that its closure really contains the parsed
`requires` and its decoder. -/

#chain_gate FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_correct_of_requires
  cites [
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geIQFTReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_requires,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_requires_decodes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_requires_holds_decodes,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_toI_sub,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_correct]
  avoids [sorryAx]

/-! ## §5  ANTI-VACUITY, GATED

⚠ A row proved from an unsatisfiable `requires` is worth nothing (`60_GE2021.prog`'s OTHER spine,
`unaryQROMSegCoh` / `ge2021Unlookup`, is exactly that: `dim ≤ cb` against `cb < dim`).  The witness
at `wExp = 1, expWire = 0, numMults = 2, nA = 1, dim = 2` goes through the SAME lowering and the
SAME row, so it cannot be satisfied by a different circuit than the one gated in §1. -/

#chain_gate FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_is_satisfiable
  cites [
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geIQFTReq,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_lower,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftCom,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_meets_its_spec,
    FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_correct]
  avoids [sorryAx]
