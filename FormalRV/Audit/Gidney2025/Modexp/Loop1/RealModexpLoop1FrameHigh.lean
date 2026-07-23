/-
  FormalRV.Audit.Gidney2025.RealModexpLoop1FrameHigh
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE MISSING loop1 HIGH-SIDE FRAME.

  loop1 (`rowLoop1Contig`) is the IDENTITY on every wire AT/ABOVE its footprint top
  `ancBase + w`.  This is the HIGH-side analogue of
  `RealModexpPerPrimeDisjoint.rowLoop4Contig_frame_low` (loop4's low-side frame) and
  of `RealModexpLoop123Chain.rowLoop1Contig_frame_low` (loop1's low-side frame): the
  SAME `applyNat_seqAll_range_succ` fold over windows, but framing wires `q >=
  ancBase + w` (via the per-window `RealModexpLoop1ContigFold.contigWindowAddStep_frame_high`)
  rather than wires `q < dlogBase`.

  ## Why `ancBase + w` is loop1's footprint top (established from the layout)

  loop1's per-window body `contigWindowAddStep` (RealModexpLoop1Contig) touches EXACTLY
  the five contiguous regions of `ContigLayout`, stacked in order:

      Q_dlog   [dlogBase,  dlogBase + bits)   -- WRITTEN (in-place accumulate)
      addend   [addBase,   addBase  + bits]   -- WRITTEN then CLEARED (+ carry)
      address  [addrBase,  addrBase + w)      -- WRITTEN then UN-copied
      QROM anc [ancBase,   ancBase  + w)      -- measure-reset
      exp win  [yBase+j*w, yBase+j*w + w)     -- READ ONLY

  Every WRITE lands strictly below `ancBase + w` (Q_dlog, addend, carry, address are
  all below `ancBase` by the layout ordering; the ancillas are the highest written
  wires, `< ancBase + w`).  The exponent region is READ ONLY and, by the layout bound
  `anc_lt_y : ancBase + w <= yBase + j*w`, sits AT/ABOVE `ancBase + w` -- so it too is
  framed by the `q >= ancBase + w` bound.  Hence `B1 := ancBase + w` is the HONEST
  footprint top: loop1 is the identity on every `q >= B1`, UNCONDITIONALLY (no
  clean-input assumption -- the per-window `_frame_high` lemma is a pure identity).

  ## The hand-off to `hLoop1FramesHigh` (HONEST layout constraint)

  The carried hypothesis `hLoop1FramesHigh` of
  `RealModexpPerPrimeDisjointBody.rowPerPrimeBody_disjoint_val` demands loop1 be the
  identity on every wire `q >= dimBody`.  The lemma here delivers the identity for
  every `q >= ancBase + w`.  So `hLoop1FramesHigh` follows EXACTLY when

      ancBase + w <= dimBody                                              (HAND-OFF)

  i.e. when the body's `dimBody` is placed at/above the TOP of loop1's whole footprint
  (`ancBase + w`).  This is a pure LAYOUT constraint on the body's offsets, and it is
  satisfiable: it just asks that loop1's address/ancilla scratch (and, a fortiori, its
  Q_dlog/addend below them) sit below `dimBody`.  `rowLoop1Contig_frame_high_of_dimBody`
  packages the hand-off directly in the `hLoop1FramesHigh` shape, so the caller can
  discharge the carried hypothesis with a single `omega`-checkable side-condition.

  HONEST NOTE (per the task's flag): in the STANDARD stacked layout of
  `RealModexpLoop123Chain` -- loop3's block at the bottom, then `Q_exponent`, then the
  SHARED `Q_dlog` HIGH, then loop1's addend/address/ancilla scratch ABOVE `Q_dlog`, then
  `Q_result` -- loop1's ancilla top `ancBase + w` sits ABOVE `dimLoop2 = addBase+bits+1`.
  The body's `dimBody` is only constrained by `hdimBody_loop2 : dimLoop2 <= dimBody`, so
  `ancBase + w <= dimBody` is an ADDITIONAL constraint the body layout must thread (it is
  NOT implied by `dimLoop2 <= dimBody` alone).  This lemma states the loop1 frame at its
  TRUE footprint top and documents the exact `ancBase + w <= dimBody` side-condition; it
  does NOT silently assume loop1's scratch is below `dimLoop2`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1ContigFold

namespace FormalRV.Audit.Gidney2025.RealModexpLoop1FrameHigh

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedComposed
open FormalRV.Shor.WindowedComposedAt
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold

/-============================================================================
  THE loop1 HIGH-SIDE FRAME.

  loop1 (`rowLoop1Contig`) frames every wire `q >= ancBase + w` (its footprint top).
  Same fold shape as `RealModexpLoop123Chain.rowLoop1Contig_frame_low` -- induct on
  `numWin` via `applyNat_seqAll_range_succ`, applying the per-window HIGH frame
  `contigWindowAddStep_frame_high` at each window -- but for the HIGH side.
============================================================================-/

/-- **THE WHOLE `rowLoop1Contig` fold frames every wire `q >= ancBase + w`** (loop1's
    footprint top).  Induct on `numWin` via `applyNat_seqAll_range_succ`, applying the
    per-window HIGH frame `contigWindowAddStep_frame_high` at each window.  This is the
    STRUCTURAL fact that -- once `ancBase + w <= dimBody` -- discharges the carried
    `hLoop1FramesHigh` of `rowPerPrimeBody_disjoint_val`: when loop1's ancilla top sits
    at/below `dimBody`, loop1 is the IDENTITY on every wire `>= dimBody`.

    The footprint bound `B1 = ancBase + w` is loop1's TRUE top: every WRITTEN wire
    (Q_dlog, addend, carry, address, QROM ancillas) is `< ancBase + w`, and the READ-ONLY
    exponent region sits at/above `ancBase + w` (layout `anc_lt_y`).  Unconditional (no
    clean-input assumption). -/
theorem rowLoop1Contig_frame_high
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin : Nat) (f : Nat → Bool)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (q : Nat) (hq : ancBase + w ≤ q) :
    EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
        Tfam numWin) f q = f q := by
  induction numWin with
  | zero => rfl
  | succ n ih =>
    unfold rowLoop1Contig at ih ⊢
    rw [applyNat_seqAll_range_succ
          (fun j => contigWindowAddStep w bits dlogBase addBase ancBase addrBase yBase (Tfam j) j)
          n f]
    rw [contigWindowAddStep_frame_high w bits dlogBase addBase ancBase addrBase yBase (Tfam n) n
          _ (hL n) q hq]
    exact ih

/-- **THE HAND-OFF -- loop1 frames every wire `>= dimBody`, given `ancBase + w <= dimBody`.**
    This packages `rowLoop1Contig_frame_high` in the EXACT shape of the carried
    `hLoop1FramesHigh` hypothesis of `RealModexpPerPrimeDisjointBody.rowPerPrimeBody_disjoint_val`,
    so the caller discharges that hypothesis by supplying only the layout side-condition
    `ancBase + w <= dimBody` (loop1's whole footprint below `dimBody`).  For any wire
    `q >= dimBody >= ancBase + w` the frame identity holds by `rowLoop1Contig_frame_high`. -/
theorem rowLoop1Contig_frame_high_of_dimBody
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin dimBody : Nat) (f : Nat → Bool)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hfoot : ancBase + w ≤ dimBody) :
    ∀ q, dimBody ≤ q →
      EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f q
        = f q := by
  intro q hq
  exact rowLoop1Contig_frame_high w bits dlogBase addBase ancBase addrBase yBase Tfam numWin f hL
    q (by omega)

/-! ## Verification gate -- both frames axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1FrameHigh.rowLoop1Contig_frame_high
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop1FrameHigh.rowLoop1Contig_frame_high_of_dimBody

end FormalRV.Audit.Gidney2025.RealModexpLoop1FrameHigh
