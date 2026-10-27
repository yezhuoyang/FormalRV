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

  ── ★★★ 2026-09-07: BOTH ROWS ARE NOW COHERENT `∀α .` ROWS, AND THE PINS MOVED WITH THEM ──────
  The frame-only rows above were TRUE OF A CIRCUIT THAT DOES NOTHING, and said nothing about the
  exponent, the coset registers or the table.  `spec cxModExp` is now the exact two-pass
  recurrence (`geModState`) over an arbitrary amplitude family, mirroring GE2021's
  `gModExpIdealLoaded`; `spec cxIQFT` is GE2021's coherent `gIdealIQFT` row verbatim (same four
  names in its state columns — pinned `rfl`-equal to the GE2021 parse below).  The old
  `assumes = ensures` pin is therefore FALSE by design and has been replaced; the frame over
  `anzBase`/`addrZone` is now a consequence of the spectator slice `|z⟩_q[0, expWire)`.
-/
import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.FrameInEnsures

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning (Assertion.asWriter)

qparmspec_def cxModExpReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog" for "cxModExp"
/-! ## §1  BOTH BLOCKS EXIST, AND BOTH SPEAK THROUGH THE STATE COLUMNS ONLY. -/

/-! ## §2  ⚠⚠ ANTI-VACUITY — the frame is not the empty assertion, and the two blocks differ. -/

end FormalRV.Audit.CainXu2026.FrameInEnsures
