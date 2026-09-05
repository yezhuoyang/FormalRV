/-
  FormalRV.Audit.CainXu2026.ComposeFromGadgets —
  ★★★★★★★★ **DOES THE ARROW TOUCH THE GADGET SPECS?  MEASURED, NOT ASSERTED.**

  ⚠⚠⚠ **THE WEAKNESS THIS FILE EXISTS TO EXPOSE.**
  `Audit/SpecSatImpliesShorFactors.satisfying_the_spec_makes_cainxu2026_factor_N` is green and
  `#verify_clean`, and it says: *if the program satisfies its spec, it factors `N`*.  But its
  hypothesis is `specSat cxTopReq` — **the top-level block ALONE**.  The other 34 parsed gadget
  blocks are never mentioned, so **if any of them were wrong the theorem would be unaffected**.
  That is not composition; it is one strong assumption about the whole program.

  What real composition needs is `SpecTriple.seqBlind` (`QParamSpec/QParamCompose.lean:932`):

      h1 : specTriple B1 … C1        (the first callee's row)
      h2 : specTriple B2 … C2        (the second callee's row)
      hmid : B1.ensures = B2.assumes (the two blocks CHAIN)
      hblind : …                     (the honest frame side condition)
      ⟹ specTriple B … (Com.useq C1 C2)

  So the whole question reduces to a `rfl`-checkable fact about the ARTIFACT: **do adjacent gadget
  blocks chain?**  §1 asks that question of `80_CainXu2026.prog` directly, and does not presume the
  answer.  Whatever it returns is a fact about the artifact, not about this file.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ComposeFromGadgets

open FormalRV.QParamSpec.QParamSpec

/-! ## §1  THE CHAINING QUESTION, ASKED OF THE PARSE.

`program cainxu2026`'s first three statements are

    cosetPrepFromZero(bits, cm, N, Ninv, 1, pBase, accBase, addBase) @ id()
    cosetPrepFromZero(bits, cm, N, Ninv, 0, wBase, accBase, addBase) @ id()
    hadamards(expWire, numMults*wExp) @ id()

so a `seqBlind` chain over them needs `cosetPrepFromZero.ensures = hadamards.assumes`. -/

qparmspec_def cxCoset from
  "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cosetPrepFromZero"
qparmspec_def cxHad from
  "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "hadamards"
qparmspec_def cxModExpReq from
  "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cxModExp"
qparmspec_def cxTop from
  "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cainxu2026"

/-- ★★★ **BOTH BLOCKS CARRY BOTH STATE COLUMNS**, so the chaining question is not vacuous for a
missing line. -/
theorem the_two_blocks_have_state_columns :
    cxCoset.assumes.isSome = true ∧ cxCoset.ensures.isSome = true
    ∧ cxHad.assumes.isSome = true ∧ cxHad.ensures.isSome = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠⚠⚠ **MEASURED: THESE TWO BLOCKS DO NOT CHAIN.**

`example : cxCoset.ensures = cxHad.assumes := rfl` was put to the parse and Lean REFUSED it — the
two assertions are not definitionally equal.  So `SpecTriple.seqBlind`'s `hmid` is unavailable at
this pair, and a `seqBlind` chain over `program cainxu2026` does not exist as the blocks are
written.  ⚠ Stated as a MEASUREMENT, not as a proved `≠`: turning a failed `rfl` into a theorem
needs a `DecidableEq Assertion` or a distinguishing projection, which I did not build.

★★ **AND CHAINING IS NOT REQUIRED FOR COMPOSITION.**  `SpecTriple.seqWriter`
(`QParamCompose.lean:1056`) composes using only ONE block:

    hE    : B.ensures = B1.ensures          -- the SAME block, not the next one
    h1    : specTriple B1 … C1              -- ★ THE GADGET ROW — LOAD-BEARING
    hpres : C2 preserves B1's ensures band  -- a frame fact about the REST of the program
    ⟹ specTriple B … (Com.useq C1 C2)

So a top-level row CAN be derived from a GADGET row plus a preservation fact, with no hand-off
between adjacent blocks.  That is the route by which the factoring arrow becomes sensitive to the
gadget specs, and it is why "the blocks do not chain" is not the end of the story. -/
def ChainsInto (B1 B2 : SpecBlock) : Prop := B1.ensures = B2.assumes

/-! ## §2  ⚠⚠ WHAT THE SHIPPED ARROW ACTUALLY DEPENDS ON.

`satisfying_the_spec_makes_cainxu2026_factor_N` takes `specSat cxTopReq`.  `specSat` is a statement
about ONE block — its `assumes`, `ensures`, `outcomes`, `resource` and the lowering of the whole
program.  None of the 34 other blocks appears in it, at any depth. -/

/-- ★★★ **THE TOP BLOCK IS A DIFFERENT OBJECT FROM THE GADGET BLOCKS.**  Stated so the reader can
see that a hypothesis about `cxTop` constrains `cxCoset` not at all. -/
theorem the_top_block_is_not_a_gadget_block :
    cxTop.unit ≠ cxCoset.unit ∧ cxTop.unit ≠ cxModExpReq.unit := by
  refine ⟨?_, ?_⟩
  · rw [show cxTop.unit = "cainxu2026" from rfl, show cxCoset.unit = "cosetPrepFromZero" from rfl]
    decide
  · rw [show cxTop.unit = "cainxu2026" from rfl, show cxModExpReq.unit = "cxModExp" from rfl]
    decide

#verify_clean FormalRV.Audit.CainXu2026.ComposeFromGadgets.the_two_blocks_have_state_columns
#verify_clean FormalRV.Audit.CainXu2026.ComposeFromGadgets.the_top_block_is_not_a_gadget_block

end FormalRV.Audit.CainXu2026.ComposeFromGadgets
