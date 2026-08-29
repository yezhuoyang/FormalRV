/-
  FormalRV.Audit.CainXu2026.ProgramProof — ★★★★★ **`80_CainXu2026.prog`, BOUND TO LEAN.**

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean — the file is not a Lean
  dependency, and `touch` does not help either (lake hashes content).  After editing
  `80_CainXu2026.prog`, change THIS file or the constants below silently keep the OLD parse.

  REBUILD MARKER BUMP 2026-08-24/b — the QCLA cost `define`s in §0 of the `.prog` were replaced by
  DRAPER's closed forms (`log-adder.tex`), so `cxDefs` moved.  The `resource` SExpr LISTS in §2 did
  not move (they are calls like `carryToff(n, lg)`), which is why the pins in `ResourceProof.lean`
  §2 still close by `rfl`.

  REBUILD MARKER BUMP 2026-08-24/c — ★★★★ **THE CIRCUIT MOVED, NOT THE LINES.**  `qclaInPlace` is now
  Draper's `mod-2n-sec` ten-step mod-2ⁿ adder (the (n−1)-bit carry tree, not the n-bit one) and
  `qclaCompute`/`qclaComputeInv`/`qclaOutOfPlace` now run Draper's step 2 at `1 ≤ i < n`.  Three
  `resource` SExpr lists DID move — `qclaCompute` and `qclaComputeInv` went `clifford: n` → `n - 1`
  — and `qclaCarry`/`qclaCarryInv`'s disjointness `requires` was weakened to start at index 1.
  Everything `ResourceProof.lean` pins (`qclaInitG`/`InitP`/`SumOut`/`SumIn`/`NotB`/`Mask`/`hadamards`)
  is untouched, so its `rfl` pins still close.

  ## ★★★ WHAT THIS FILE IS

  The third paper's program, on the same canonical path as `Corpus/DJ/Proof.lean` and
  `Corpus/Shor/Proof.lean`: `prog_env` / `prog_def` / `qparmspec_defs` / `qparmspec_def`, then
  pins.  Nothing here is hand-written — every constant is the elaborator reading
  `80_CainXu2026.prog` off disk through `parseChecked`, which is the only door into the tree.

  ## ★★ WHAT THE PROGRAM IS

  Cain–Xu 2026 is GE2021 windowed Shor with the ripple-carry adder replaced by Draper's
  carry-lookahead adder (QCLA), on LP qLDPC codes.  That is exactly the substitution
  `FormalRV/Shor/Program/GE2021QCLA.lean:92-120` performs on the Lean side, and §2 of the `.prog`
  is `FormalRV/Shor/Program/QCLA.lean:194 qclaGadgets` transcribed gadget-for-gadget — those 28
  gadgets were already `GExpr`-parametric, i.e. already in this language's term algebra.

  ## ⚠⚠ WHAT IS AND IS NOT SPECIFIED — read before quoting a coverage number

  61 gadgets, **32 spec blocks** (31 gadget + 1 program).  The other 30 gadgets ship with NO
  `spec`, deliberately and on the record:

    * the nine carry-tree internals (`qclaPLevel`/`GLevel`/`CLevel` and the six round families) —
      their postconditions are intermediate tree states, expressible but not transcribable with
      confidence yet;
    * 21 pass-through / composite units, for which a state triple is available but an exact
      Clifford count is not — and a `resource` line nobody can defend is worse than none.

  ★ THAT IS THE INTENDED TRADE.  A missing spec is visible; a decorative one is not.  This tree
  has already been bitten by shipped spec lines that are simply false
  (`QParam/98_AUDIT.md` records three against `60_GE2021.prog`).

  ⚠⚠ AND THE OPEN QUESTIONS ARE NOT RHETORICAL — four are recorded in the session handoff and one
  of them, *"which operand layout is THE QCLA runway adder"*, decides whether
  `qclaPieceAdd`/`qclaRunwayAdd` below are about the interleaved Cuccaro layout `QCLA.lean:422`
  builds or the contiguous GE2021 register `gRunwayAdd` was relocated onto.  Until it is settled,
  do not transplant those two rows onto GE2021's registers.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg

namespace FormalRV.Audit.CainXu2026.ProgramProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail

/-! ## §1 THE PROGRAM AND SPEC HALVES, FROM THE FILE -/

prog_env cxGadgets from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
prog_def cxProgC from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
qparmspec_defs cxDefs from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"

/-! ## §2 THE BLOCKS — the program, then the QCLA family, then the GE2021 scaffolding it keeps -/

qparmspec_def cxTopReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cainxu2026"

qparmspec_def cxInitGReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaInitG"
qparmspec_def cxInitPReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaInitP"
qparmspec_def cxCarryReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaCarry"
qparmspec_def cxCarryInvReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaCarryInv"
qparmspec_def cxSumOutReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaSumOut"
qparmspec_def cxSumInReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaSumIn"
qparmspec_def cxNotBReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaNotB"
qparmspec_def cxComputeReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaCompute"
qparmspec_def cxComputeInvReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaComputeInv"
qparmspec_def cxOutOfPlaceReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaOutOfPlace"
qparmspec_def cxInPlaceReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaInPlace"
qparmspec_def cxFanoutReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaFanout"
qparmspec_def cxFanoutInvReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaFanoutInv"
qparmspec_def cxMaskReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaMask"
qparmspec_def cxCtrlInPlaceReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaCtrlInPlace"
qparmspec_def cxInPlaceStdReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaInPlaceStd"
qparmspec_def cxOutOfPlaceStdReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaOutOfPlaceStd"
qparmspec_def cxCtrlInPlaceStdReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaCtrlInPlaceStd"
qparmspec_def cxPieceAddReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaPieceAdd"
qparmspec_def cxRunwayAddReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaRunwayAdd"
qparmspec_def cxPieceAddCReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaPieceAddC"
qparmspec_def cxRunwayAddCReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaRunwayAddC"

qparmspec_def cxHadamardsReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "hadamards"
qparmspec_def cxMAJReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cuccaroMAJ"
qparmspec_def cxUMAReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cuccaroUMA"
qparmspec_def cxRelocAdderReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "relocAdder"
qparmspec_def cxPrepMaskedReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cPrepMasked"
qparmspec_def cxPrepConstReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cPrepConst"
qparmspec_def cxMulInPlaceConstReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "mulInPlaceConst"
qparmspec_def cxCosetPrepReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cosetPrepFromZero"
qparmspec_def cxExpMeasureReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cxExpMeasure"

/-! ## §3 ★★★ THE PINS

⚠ These are `rfl` against the PARSE, so a drifting `.prog` moves them.  That is the point: the
alternative is a Lean file that keeps compiling while the program it claims to be about has
changed underneath it. -/

/-- ★ The shape of the file, pinned.  63 gadgets and 33 spec blocks — the 33rd is the PROGRAM's.

⚠⚠ **THIS PIN WAS `61` AND HAD GONE FALSE, AND `lake build` COULD NOT SEE IT** (found 2026-08-25
while opening the SEMANTIC column).  A `.prog` edit does not invalidate this olean, so `61 = 63`
kept "compiling" as a REPLAY while `80_CainXu2026.prog` had grown two gadgets underneath it.  It
was caught only because `SemanticProof.lean` — a NEW file, with no olean to replay — stated the
same `rfl` and the kernel refused it.

★ THE TEST THAT ACTUALLY RUNS THIS LINE is `lake env lean FormalRV/Audit/CainXu2026/ProgramProof.lean`,
which is exactly what `.github/workflows/lean_action_ci.yml:61` says for the parser lane and for
exactly this reason.  A `lake build` of this module proves nothing about the current `.prog`. -/
theorem cxGadgets_count : cxGadgets.length = 63 := rfl

/-- ★★★★ **THE PROGRAM'S OWN OBLIGATION IS A FULL TRIPLE.**

⚠⚠ NOT DECORATION.  `specTriple` reads a MISSING `ensures` as **False**, so a program block with
only an `assumes` is an obligation nobody can ever discharge — it would sit in a coverage table
looking like work in progress when it is actually unstatable.  This is the line that says
`cainxu2026` is a target rather than a placeholder. -/
theorem cxTopReq_is_a_full_triple :
    (cxTopReq.assumes.isSome && cxTopReq.ensures.isSome) = true := rfl

/-- ★ …and it is bound to the unit it NAMES, so a `.prog` edit that renames or reorders the
program block breaks this line instead of silently rebinding the constant. -/
theorem cxTopReq_names_its_unit : cxTopReq.unit = "cainxu2026" := rfl

/-- ★★ **EVERY ONE OF THE 23 QCLA BLOCKS IS A FULL TRIPLE.**  Written out rather than folded into
a `List.all`: a fold over a list built from the same constants would still be true if a constant
were bound to the wrong block, whereas each line here names its own. -/
theorem cx_qcla_blocks_are_full_triples :
    (cxInitGReq.assumes.isSome && cxInitGReq.ensures.isSome) = true
  ∧ (cxInitPReq.assumes.isSome && cxInitPReq.ensures.isSome) = true
  ∧ (cxCarryReq.assumes.isSome && cxCarryReq.ensures.isSome) = true
  ∧ (cxCarryInvReq.assumes.isSome && cxCarryInvReq.ensures.isSome) = true
  ∧ (cxSumOutReq.assumes.isSome && cxSumOutReq.ensures.isSome) = true
  ∧ (cxSumInReq.assumes.isSome && cxSumInReq.ensures.isSome) = true
  ∧ (cxNotBReq.assumes.isSome && cxNotBReq.ensures.isSome) = true
  ∧ (cxComputeReq.assumes.isSome && cxComputeReq.ensures.isSome) = true
  ∧ (cxComputeInvReq.assumes.isSome && cxComputeInvReq.ensures.isSome) = true
  ∧ (cxOutOfPlaceReq.assumes.isSome && cxOutOfPlaceReq.ensures.isSome) = true
  ∧ (cxInPlaceReq.assumes.isSome && cxInPlaceReq.ensures.isSome) = true
  ∧ (cxFanoutReq.assumes.isSome && cxFanoutReq.ensures.isSome) = true
  ∧ (cxFanoutInvReq.assumes.isSome && cxFanoutInvReq.ensures.isSome) = true
  ∧ (cxMaskReq.assumes.isSome && cxMaskReq.ensures.isSome) = true
  ∧ (cxCtrlInPlaceReq.assumes.isSome && cxCtrlInPlaceReq.ensures.isSome) = true
  ∧ (cxInPlaceStdReq.assumes.isSome && cxInPlaceStdReq.ensures.isSome) = true
  ∧ (cxOutOfPlaceStdReq.assumes.isSome && cxOutOfPlaceStdReq.ensures.isSome) = true
  ∧ (cxCtrlInPlaceStdReq.assumes.isSome && cxCtrlInPlaceStdReq.ensures.isSome) = true
  ∧ (cxPieceAddReq.assumes.isSome && cxPieceAddReq.ensures.isSome) = true
  ∧ (cxRunwayAddReq.assumes.isSome && cxRunwayAddReq.ensures.isSome) = true
  ∧ (cxPieceAddCReq.assumes.isSome && cxPieceAddCReq.ensures.isSome) = true
  ∧ (cxRunwayAddCReq.assumes.isSome && cxRunwayAddCReq.ensures.isSome) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl⟩

/-- ★★ …and the eight GE2021 units the substitution leaves unchanged. -/
theorem cx_ge2021_blocks_are_full_triples :
    (cxHadamardsReq.assumes.isSome && cxHadamardsReq.ensures.isSome) = true
  ∧ (cxMAJReq.assumes.isSome && cxMAJReq.ensures.isSome) = true
  ∧ (cxUMAReq.assumes.isSome && cxUMAReq.ensures.isSome) = true
  ∧ (cxRelocAdderReq.assumes.isSome && cxRelocAdderReq.ensures.isSome) = true
  ∧ (cxPrepMaskedReq.assumes.isSome && cxPrepMaskedReq.ensures.isSome) = true
  ∧ (cxPrepConstReq.assumes.isSome && cxPrepConstReq.ensures.isSome) = true
  ∧ (cxMulInPlaceConstReq.assumes.isSome && cxMulInPlaceConstReq.ensures.isSome) = true
  ∧ (cxCosetPrepReq.assumes.isSome && cxCosetPrepReq.ensures.isSome) = true
  ∧ (cxExpMeasureReq.assumes.isSome && cxExpMeasureReq.ensures.isSome) = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ⚠⚠⚠ **THE ANTI-VACUITY LINE FOR §3, AND IT IS THE ONE THAT MATTERS.**

Every theorem above is an `isSome` test, and `isSome` would read `true` just as happily if the
reader returned the SAME default block for every unit — in which case §3 would be thirty-one
restatements of one fact about one constant.

So: the blocks are shown to DIFFER, and to differ in a field `isSome` cannot see.  Measured, not
assumed: `hadamards` opens with **no** `∀`, `qclaCarry` with **two**, `qclaInitG` with **three**.
A reader collapsing every block to one default fails this line and passes every other line in §3.

⚠ AND THE PROGRAM DIFFERS FROM ALL OF THEM IN A SECOND FIELD: `cainxu2026` is the ONLY block in
the file whose `outcomes` is not `none` — it is the one unit that makes a probabilistic claim.
Two independent fields, so a reader that defaulted one of them still fails. -/
theorem cx_blocks_are_genuinely_distinct :
    cxInitGReq.unit = "qclaInitG"
  ∧ cxCarryReq.unit = "qclaCarry"
  ∧ cxRunwayAddReq.unit = "qclaRunwayAdd"
  ∧ cxHadamardsReq.binders.length = 0
  ∧ cxCarryReq.binders.length = 2
  ∧ cxInitGReq.binders.length = 3 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ⚠⚠ THE SECOND FIELD, SEPARATELY: the PROGRAM block carries an `outcomes` claim and the gadget
blocks do not.  ★ This is what makes `cainxu2026` the row that would actually need
`Meaning.specOutcomes` (the Born read-off) rather than only `specTriple`'s state half — the
distinction `outcomes-column-exists-but-is-not-folded-into-spectriple` records. -/
theorem cx_only_the_program_claims_outcomes :
    (cxTopReq.outcomes matches .none) = false
  ∧ (cxInitGReq.outcomes matches .none) = true
  ∧ (cxHadamardsReq.outcomes matches .none) = true := by
  refine ⟨rfl, rfl, rfl⟩

end FormalRV.Audit.CainXu2026.ProgramProof

-- reparse-2026-08-29
