/-
  FormalRV.Audit.CainXu2026.FrameInEnsures —
  ★★★★★★★★ **THE FRAME BELONGS IN `ensures`, AND `cxModExp`/`cxIQFT` NOW PUT IT THERE.**

  ⚠⚠⚠ **WHY `cainxu2026`'s TOP-LEVEL ROW WAS UNREACHABLE FROM THE OTHER 32.**
  `program cainxu2026` calls `cxModExp` and `cxIQFT`, and NEITHER CARRIED A SPEC.  Its `ensures`
  says `ancZone` and `addrZone` end at `|0⟩`; `cxModExp` is what cleans them, and `cxIQFT` runs
  afterwards.  With no block for either, a caller had nothing to cite and had to reach THROUGH the
  call boundary into a circuit-level lemma — which is exactly what composing local specs forbids.

  A census of all three papers found the same shape everywhere, so this was never a CainXu quirk:
  **Gidney2025 14, GE2021 9, CainXu 14 distinct gadgets are called from a SPEC'D unit while
  carrying no spec of their own.**

  ── ★★ THE FIX, AND WHY IT NEEDED NO NEW COLUMN ───────────────────────────────
  A first attempt added `preserves`/`touches` columns.  That was wrong and has been reverted: **a
  frame is just a postcondition.**  "This band is unchanged" is written by naming the band in BOTH
  `assumes` and `ensures`, joined to whatever else the block says with `⊗`:

      assumes  {{ |0⟩_q[anzBase, …) ⊗ |0⟩_q[addrZone, …) }}
      ensures  {{ |0⟩_q[anzBase, …) ⊗ |0⟩_q[addrZone, …) }}

  The only real obstacle was that `cxIQFT(wExp, expWire, numMults, nA)` had no parameter that could
  SPELL `anzBase`.  That is a `.prog` fix, not a language fix: the gadget now takes the seven extra
  names, its BODY IS UNCHANGED, and its spec can say what it leaves alone.

  ⚠ `spec cxIQFT` deliberately says NOTHING about the exponent band.  `specTriple` constrains the
  bands an `ensures` NAMES and is silent about the rest, so a partial postcondition is SOUND — it is
  simply weaker.  The exponent band's own row (the IQFT's Σ/ω output, the idiom `gGradientPrep`
  already uses) is a separate obligation and is not claimed here.

  This file PINS THE PARSE — the obligation must BE the parse, never a Lean restatement.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.FrameInEnsures

open FormalRV.QParamSpec.QParamSpec

qparmspec_def cxModExpReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cxModExp"
qparmspec_def cxIQFTReq   from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cxIQFT"

/-! ## §1  BOTH BLOCKS EXIST, AND BOTH SPEAK THROUGH THE STATE COLUMNS ONLY. -/

/-- ★★★★★★ **`cxModExp` HAS A STATE ROW.**  Before 2026-08-31 this gadget carried no spec at all,
so the two work bands it owns had nothing said about them by any column of the file. -/
theorem cxModExp_has_both_state_columns :
    cxModExpReq.assumes.isSome = true ∧ cxModExpReq.ensures.isSome = true :=
  ⟨rfl, rfl⟩

/-- ★★★★★★★ **`cxIQFT`'s FRAME IS AN `ensures`.**  No new column: the bands it preserves are named
in the postcondition, exactly as the value it computes would be. -/
theorem cxIQFT_states_its_frame_in_the_state_columns :
    cxIQFTReq.assumes.isSome = true ∧ cxIQFTReq.ensures.isSome = true :=
  ⟨rfl, rfl⟩

/-- ★★★★★★★★ **THE FRAME IS THE *SAME* ASSERTION ON BOTH SIDES.**  That equality IS the claim "this
band is unchanged" — and stating it as a theorem is what stops the two sides from drifting apart
into an accidental value change. -/
theorem cxIQFT_assumes_and_ensures_are_the_same_bands :
    cxIQFTReq.assumes = cxIQFTReq.ensures := rfl

/-! ## §2  ⚠⚠ ANTI-VACUITY — the frame is not the empty assertion, and the two blocks differ. -/

/-- ★★★ **THE FRAME NAMES TWO BANDS, NOT ZERO.**  An `ensures` that named nothing would be
satisfied by every channel; this pins that the shipped block names the `⊗` of two writers. -/
theorem cxIQFT_frame_names_a_tensor_of_two_bands :
    ∃ l r, cxIQFTReq.ensures = some { ket := .w (Writer.tensor l r) } :=
  ⟨_, _, rfl⟩

/-- ★★★ …and `cxModExp` is a DIFFERENT block, so §1 is not reading one block twice. -/
theorem the_two_blocks_are_distinct : cxModExpReq.unit ≠ cxIQFTReq.unit := by
  rw [show cxModExpReq.unit = "cxModExp" from rfl, show cxIQFTReq.unit = "cxIQFT" from rfl]
  decide

#verify_clean FormalRV.Audit.CainXu2026.FrameInEnsures.cxModExp_has_both_state_columns
#verify_clean FormalRV.Audit.CainXu2026.FrameInEnsures.cxIQFT_states_its_frame_in_the_state_columns
#verify_clean FormalRV.Audit.CainXu2026.FrameInEnsures.cxIQFT_assumes_and_ensures_are_the_same_bands
#verify_clean FormalRV.Audit.CainXu2026.FrameInEnsures.cxIQFT_frame_names_a_tensor_of_two_bands
#verify_clean FormalRV.Audit.CainXu2026.FrameInEnsures.the_two_blocks_are_distinct

end FormalRV.Audit.CainXu2026.FrameInEnsures
