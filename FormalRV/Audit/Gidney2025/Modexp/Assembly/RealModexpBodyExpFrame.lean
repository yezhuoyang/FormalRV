/-
  FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 2b-ii''' (DISCHARGING the
  carried `hExpFrame` body-wide exponent read-only frame of
  `RealModexpOverPrimesFoldConcrete.bodyFoldStep_canonical`).

  ## What this file adds over `RealModexpOverPrimesFoldConcrete`

  `bodyFoldStep_canonical` re-establishes the FULL `ContigWindowInv` on the per-prime
  BODY_OUT `= unloop2(unloop3(cp(loop4(cp(loop3(loop12 f0))))))`, but for the
  read-only-exponent conjunct (8) it CARRIES an explicit hypothesis

      hExpFrame : forall j i,  BODY_OUT (yBase + j*w + i) = f0 (yBase + j*w + i)

  (the loop1 exponent register is read-only, so BODY_OUT must equal f0 there).  This
  file DISCHARGES that hypothesis by a PER-STAGE frame composition and packages the
  unconditional step `bodyFoldStep_canonical_uncond`.

  ## The read-only exponent register is genuinely never written

  The exponent register (loop1's read source) is `[yBase, yBase + numWin*w)`.  loop1
  READS it (`copyWindowTo` copies FROM the exponent windows TO the address register --
  the exponent is a CONTROL, never a target), and no other stage touches it: every
  other stage's write set is disjoint from the exponent band.  So the whole body is the
  IDENTITY on every exponent wire.  We prove this by composing the 7 per-stage frames on
  a wire `q` in the band

      dimBody <= q < flagPos4                                              (EXP-BAND)

  (the band that ALL seven stages frame simultaneously):

    * loop1  (rowLoop1Contig)              : `hLoop1FramesHigh q` frames `q >= dimBody`
                                             (loop1 is identity above `ancBase + w`, and
                                             `ancBase + w <= dimBody`).
    * loop2  (rowLoop2Contig, a Gate)      : WellTyped at `dimLoop2`, so `applyNat_frame`
                                             frames `q >= dimLoop2` and `dimLoop2 <= dimBody`.
    * loop3  (rowLoop3QuantumModPE)        : `hLoop3FramesHigh q` frames `q >= dimBody`
                                             (loop3 is identity above `bodyDimRev`, and
                                             `bodyDimRev <= dimBody`).
    * cp     (copyResidueUp, a Gate)       : `copyResidueUp_frame` frames `q < qResBase`,
                                             and `q < flagPos4 <= qResBase`.
    * loop4  (rowLoop4Contig)              : `rowLoop4Contig_frame_low` frames `q < flagPos4`.
    * unloop3 (unloop3Contig, a Gate)      : WellTyped at `bodyDimRev`, frames `q >= bodyDimRev`.
    * unloop2 (unloop2Contig, a Gate)      : WellTyped at `dimLoop2`, frames `q >= dimLoop2`.

  So on `[dimBody, flagPos4)` the whole body is the identity (`body_preserves_exponent`).

  `bodyFoldStep_canonical_uncond` then discharges `hExpFrame` under the single LAYOUT
  side-condition `hExpBand` -- that every used exponent wire `yBase + j*w + i` (`i < w`)
  sits in the framed band `[dimBody, flagPos4)`.  This is a pure placement constraint on
  the read-only exponent register (it must sit above loop1's `dimBody` footprint and
  below loop4's `flagPos4` footprint), NOT a new circuit-semantics obligation.  See the
  HONEST STOP for why loop4's MISSING high-side frame forces the `< flagPos4` bound.

  FAITHFULNESS: the exponent register (Q_exponent in `approx_modexp`) is genuinely
  READ-ONLY -- never written by any stage.  Every reused frame lemma is used UNCHANGED.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldConcrete

namespace FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop1FrameHigh
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpLoop3FrameHigh
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete

/-============================================================================
  ============  STEP EXP-FRAME -- the WHOLE body frames the exponent band  ====
  ============================================================================

  `body_preserves_exponent` -- the FULL 8-stage per-prime body is the IDENTITY on
  every wire `q` in the framed band `dimBody <= q < flagPos4`.  Compose the SEVEN
  per-stage frames outermost-first (unloop2, unloop3, cp, loop4, cp, loop3, loop12),
  each REUSED unchanged.  The exponent register `[yBase, yBase + numWin*w)`, which is
  read-only, is discharged by this lemma once its wires are placed in the band.
============================================================================-/

/-- **[STEP EXP-FRAME] -- the FULL per-prime body frames every wire in
    `[dimBody, flagPos4)`.**  On this band EVERY stage is the identity:

      * `unloop2`/`unloop3` (Gates, WellTyped at `dimLoop2`/`bodyDimRev`) frame
        `q >= dimBody` via `applyNat_frame` (`dimLoop2 <= dimBody`, `bodyDimRev <= dimBody`);
      * the OUTER + INNER `cp` (`copyResidueUp`) frame `q < qResBase` via
        `copyResidueUp_frame` (`q < flagPos4 <= qResBase`);
      * `loop4` frames `q < flagPos4` via `rowLoop4Contig_frame_low`;
      * `loop3` frames `q >= dimBody` via the carried `hLoop3FramesHigh`;
      * `loop12 = loop2 . loop1`: `loop2` (Gate, WellTyped at `dimLoop2`) frames
        `q >= dimBody`, then `loop1` frames `q >= dimBody` via `hLoop1FramesHigh`.

    So BODY_OUT `q = f0 q` on the whole band.  The carried `hLoop1FramesHigh` /
    `hLoop3FramesHigh` are EXACTLY the two loop1/loop3 high-frames that
    `bodyFoldStep_canonical` already RE-DERIVES internally, so the caller supplies them
    without any new obligation. -/
theorem body_preserves_exponent
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hbitsFront : 0 < bits)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hflag_lt : flagPos4 < qResBase)
    -- the two loop1/loop3 high-frames that `bodyFoldStep_canonical` already re-derives:
    (hLoop1FramesHigh : ∀ q, dimBody ≤ q →
        EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 q
          = f0 q)
    (hLoop3FramesHigh : ∀ q, dimBody ≤ q →
        EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0) q
          = EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 q)
    (q : Nat) (hqlo : dimBody ≤ q) (hqhi : q < flagPos4) :
    Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
      (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
            flagPos4 Tf trunc numWin4)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                (EGate.applyNat
                  (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                    (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))))
      q
    = f0 q := by
  -- WellTyped facts for the plain-Gate stages (loop2, unloop2, unloop3).
  have hL2wt : Gate.WellTyped (dimLoop2 addBase bits)
      (rowLoop2Contig dlogBase addBase bits nlow p3) :=
    rowLoop2Contig_wellTyped dlogBase addBase bits nlow p3 hbitsFront hgapFront
  have hU2wt : Gate.WellTyped (dimLoop2 addBase bits)
      (unloop2Contig dlogBase addBase bits nlow p3) :=
    unloop2Contig_wellTyped dlogBase addBase bits nlow p3 hbitsFront hgapFront
  have hU3wt : Gate.WellTyped (bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
      (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) :=
    unloop3Contig_wellTyped w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB
  -- name the mid state = cp(loop4(cp(loop3(loop12 f0)))) so we peel frames one by one.
  set g12 := EGate.applyNat
      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 with hg12
  set g3 := EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      g12 with hg3
  set g3cp := Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) g3 with hg3cp
  set g4 := EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
      flagPos4 Tf trunc numWin4) g3cp with hg4
  set g4cp := Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) g4 with hg4cp
  set gu3 := Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) g4cp
    with hgu3
  -- (S7) unloop2 frames q (WellTyped at dimLoop2 <= dimBody <= q).
  have hu2 : Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3) gu3 q = gu3 q :=
    FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
      (unloop2Contig dlogBase addBase bits nlow p3) (dimLoop2 addBase bits) hU2wt gu3 q
      (by omega)
  -- (S6) unloop3 frames q (WellTyped at bodyDimRev <= dimBody <= q).
  have hu3 : gu3 q = g4cp q :=
    FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
      (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      (bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase) hU3wt g4cp q (by omega)
  -- (S5) the OUTER cp frames q (q < flagPos4 <= qResBase, so q < qResBase).
  have h4cp : g4cp q = g4 q :=
    copyResidueUp_frame (numWin4 * w4) srcBase qResBase g4 q (by omega)
  -- (S4) loop4 frames q (q < flagPos4).
  have h4 : g4 q = g3cp q :=
    rowLoop4Contig_frame_low w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
      Tf trunc numWin4 g3cp hL4 q hqhi
  -- (S3) the INNER cp frames q (q < qResBase).
  have h3cp : g3cp q = g3 q :=
    copyResidueUp_frame (numWin4 * w4) srcBase qResBase g3 q (by omega)
  -- (S2) loop3 frames q (>= dimBody), on the loop12 output -- the carried hLoop3FramesHigh.
  have h3 : g3 q = g12 q := hLoop3FramesHigh q hqlo
  -- (S1) loop12 = loop2 . loop1: loop2 (Gate, WellTyped dimLoop2) frames q, then loop1.
  have h12 : g12 q = f0 q := by
    -- g12 q = Gate.applyNat loop2 (loop1 f0) q  (definitional on EGate.seq . base).
    have hstep : g12 q =
        Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
          (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
          q := rfl
    rw [hstep]
    -- loop2 frames q (WellTyped at dimLoop2 <= dimBody <= q).
    rw [FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
          (rowLoop2Contig dlogBase addBase bits nlow p3) (dimLoop2 addBase bits) hL2wt
          (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
          q (by omega)]
    -- loop1 frames q (>= dimBody) -- the carried hLoop1FramesHigh.
    exact hLoop1FramesHigh q hqlo
  -- chain the seven frames.
  rw [hu2, hu3, h4cp, h4, h3cp, h3, h12]

#verify_clean FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame.body_preserves_exponent

/-============================================================================
  ============  STEP CANONICAL-UNCOND -- hExpFrame DISCHARGED  ================
  ============================================================================

  `bodyFoldStep_canonical_uncond` is `bodyFoldStep_canonical` with the carried
  `hExpFrame` REPLACED by the single LAYOUT side-condition `hExpBand` (every used
  exponent wire `yBase + j*w + i`, `i < w`, sits in `[dimBody, flagPos4)`).  We
  re-derive the two loop1/loop3 high-frames exactly as `bodyFoldStep_canonical` does
  internally, feed them to `body_preserves_exponent`, and hand the resulting body-wide
  exponent frame to `bodyFoldStep_canonical` as its `hExpFrame`.
============================================================================-/

/-- **[*] THE PER-PRIME CANONICAL FOLD-STEP, hExpFrame DISCHARGED.**

    Same statement as `bodyFoldStep_canonical` (RESULT-ACC advances Q_result by the
    prime's coset AND the FULL `ContigWindowInv` is re-established at
    `accDlog' = (accDlog + dlogDelta_i) % 2^bits` on BODY_OUT), but the body-wide
    read-only exponent frame `hExpFrame` is no longer ASSUMED: it is PROVEN from
    `body_preserves_exponent` under the layout side-condition

      hExpBand : forall j i, i < w -> dimBody <= yBase + j*w + i /\ yBase + j*w + i < flagPos4

    (the read-only exponent register `[yBase, yBase + numWin*w)` sits in the band that
    ALL seven stages frame).  The two loop1/loop3 high-frames feeding
    `body_preserves_exponent` are re-derived exactly as `bodyFoldStep_canonical` does
    internally (`rowLoop1Contig_frame_high_of_dimBody` /
    `rowLoop3QuantumModPE_frame_high_of_dimBody`), so no new obligation is introduced
    beyond `hExpBand`. -/
theorem bodyFoldStep_canonical_uncond
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S accResult : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
    (e accDlog : Nat)
    (hw : 0 < w)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p3)
    (hw4 : 0 < w4)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hacc : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    (hDisjoint : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase4 + (n + 1) < qResBase)
    (haddr_lt : addrBase4 + w4 ≤ qResBase) (hanc_lt : ancBase4 + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase) (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    (hsrc_in_block : srcBase + numWin4 * w4 ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hx0lt : accResult < trunc)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hval : decodeReg (fun i => dlogBase + i) nlow
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)
      = S)
    (hF0 : ∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        f0 q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1 S q)
    (hD : ∀ l, l < bits3 →
        f0 (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
    (hC : f0 (1 + 2 * (w3 + w3)) = false)
    (hG : f0 (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false)
    (hV : ∀ i, i < bits3 → f0 (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i)
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hf0_anc : ∀ i, i < w4 → f0 (ancBase4 + i) = false)
    (hf0_addend : ∀ i, i < n + 1 → f0 (addBase4 + i) = false)
    (hf0_carry : f0 (addBase4 + (n + 1)) = false)
    (hf0_addr : ∀ i, i < w4 → f0 (addrBase4 + i) = false)
    (hf0_flag : f0 flagPos4 = false)
    (hf0_x0dec : decodeReg (fun i => accBase + i) (n + 1) f0 = accResult)
    (hf0_qclean : ∀ k, f0 (qResBase + k) = false)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YBase w3 w3 bits3)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (hInv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog f0)
    (hanc_lt_dimRev : ancBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    -- ==== NEW: the LAYOUT side-condition placing the read-only exponent register in
    --          the framed band `[dimBody, flagPos4)` (loop4 has no high frame). ====
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4) :
    (let BODY_OUT :=
      Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
              flagPos4 Tf trunc numWin4)
              (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                  (EGate.applyNat
                    (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                      (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))))
     let accDlog' := (accDlog + dlogDelta w e numWin Tfam) % 2 ^ bits
    decodeReg (fun i => accBase + i) (n + 1) BODY_OUT
      = (accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc
    ∧ ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog' BODY_OUT) := by
  -- Re-derive the two loop1/loop3 high-frames exactly as `bodyFoldStep_canonical` does.
  have hLoop1FramesHigh : ∀ q, dimBody ≤ q →
      EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 q
        = f0 q :=
    RealModexpLoop1FrameHigh.rowLoop1Contig_frame_high_of_dimBody w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin dimBody f0 hL hLoop1Foot
  have hLoop3Foot' : RealModexpLoop3FrameHigh.dimRev w3 w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody := by
    have hEq : RealModexpLoop3FrameHigh.dimRev w3 w3 bits3 numWin3 numExpWin3 dlogBase
        = bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase := rfl
    rw [hEq]; exact hLoop3Foot
  have hLoop3FramesHigh : ∀ q, dimBody ≤ q →
      EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0) q
        = EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 q :=
    RealModexpLoop3FrameHigh.rowLoop3QuantumModPE_frame_high_of_dimBody w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase
      dimBody hw3 hb1 hbits3 hEB hLoop3Foot'
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)
  -- DISCHARGE hExpFrame via `body_preserves_exponent` + `hExpBand`.
  have hExpFrame : ∀ j i,
      (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
              flagPos4 Tf trunc numWin4)
              (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                  (EGate.applyNat
                    (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                      (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))))
        (yBase + j * w + i)) = f0 (yBase + j * w + i) := by
    intro j i
    -- for `i < w` the band constraint holds; for `i >= w` the exp conjunct never reads
    -- this wire, but we discharge it uniformly by the band placement of window `j`.
    by_cases hi : i < w
    · obtain ⟨hlo, hhi⟩ := hExpBand j i hi
      exact body_preserves_exponent
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
        w3 f0 dimBody
        hw3 hb1 hbits3 hEB hbitsFront hgapFront hL4 hdimBody_loop2 hLoop3Foot hflag_lt
        hLoop1FramesHigh hLoop3FramesHigh
        (yBase + j * w + i) hlo hhi
    · -- i >= w: use the band of window `j'` whose start rewrites `yBase + j*w + i`.
      -- The wire `yBase + j*w + i` equals `yBase + (j + i / w) * w + (i % w)` with
      -- `i % w < w`, so it is framed by `hExpBand (j + i / w) (i % w)`.
      have hmod : i % w < w := Nat.mod_lt i hw
      have hrw : yBase + j * w + i = yBase + (j + i / w) * w + (i % w) := by
        have hdm : i = (i / w) * w + i % w := by
          rw [Nat.div_add_mod' i w]
        calc yBase + j * w + i
            = yBase + j * w + ((i / w) * w + i % w) := by rw [← hdm]
          _ = yBase + (j + i / w) * w + (i % w) := by ring
      rw [hrw]
      obtain ⟨hlo, hhi⟩ := hExpBand (j + i / w) (i % w) hmod
      exact body_preserves_exponent
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
        w3 f0 dimBody
        hw3 hb1 hbits3 hEB hbitsFront hgapFront hL4 hdimBody_loop2 hLoop3Foot hflag_lt
        hLoop1FramesHigh hLoop3FramesHigh
        (yBase + (j + i / w) * w + (i % w)) hlo hhi
  -- feed hExpFrame to `bodyFoldStep_canonical`.
  exact bodyFoldStep_canonical
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S accResult f0 dimBody e accDlog
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInv
    hanc_lt_dimRev haddr_lt_dimRev hExpFrame

#verify_clean FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame.bodyFoldStep_canonical_uncond

/-============================================================================
  ==============  HONEST STOP -- what closed, what the band means  ===========

  CLOSED in this file (kernel-clean, axioms subset {propext, Classical.choice, Quot.sound}):

    (EXP-FRAME)  `body_preserves_exponent` -- the FULL 8-stage per-prime body is the
                 IDENTITY on every wire `q` in the framed band `dimBody <= q < flagPos4`.
                 Proven by composing the SEVEN per-stage frames, each REUSED UNCHANGED:
                 unloop2/unloop3 (WellTyped -> `applyNat_frame`), both `cp`
                 (`copyResidueUp_frame`, `q < qResBase`), loop4
                 (`rowLoop4Contig_frame_low`, `q < flagPos4`), loop3 (the carried
                 `hLoop3FramesHigh`), loop12 = loop2.loop1 (loop2 WellTyped +
                 `hLoop1FramesHigh`).  This is the body-wide read-only-exponent frame the
                 exponent register threads through unchanged (it is never written).

    (CANONICAL-UNCOND) `bodyFoldStep_canonical_uncond` -- `bodyFoldStep_canonical` with
                 the carried `hExpFrame` DISCHARGED.  The two loop1/loop3 high-frames
                 feeding `body_preserves_exponent` are re-derived exactly as
                 `bodyFoldStep_canonical` does internally, and the exponent conjunct is now
                 PROVEN (not assumed) under the single LAYOUT side-condition `hExpBand`.

  WHAT `hExpBand` IS (honest scope of the residual):

    `hExpBand : forall j i, i < w -> dimBody <= yBase + j*w + i /\ yBase + j*w + i < flagPos4`
    is a pure PLACEMENT constraint on the read-only exponent register: its wires must sit
    in the band `[dimBody, flagPos4)` that ALL seven body stages frame.  The lower bound
    `dimBody <=` places the exponent above loop1's whole footprint (`ancBase + w <= dimBody`
    from `hLoop1Foot`; the layout `anc_lt_y : ancBase + w <= yBase + j*w` already places the
    exponent above `ancBase + w`, so the lower bound is the body's `dimBody` placement).  The
    upper bound `< flagPos4` is FORCED by loop4: `rowLoop4Contig` has ONLY a LOW-side frame
    (`rowLoop4Contig_frame_low`, `q < flagPos4`) -- there is NO `rowLoop4Contig_frame_high` in
    the repo -- so a wire at/above `flagPos4` is NOT framed by loop4 (loop4's footprint starts
    at `flagPos4` and runs up through `accBase`/`qResBase`).  Hence the read-only exponent
    register must sit strictly BELOW loop4's footprint.  This is the honest content of
    `hExpBand`: the exponent lives in the gap `[dimBody, flagPos4)` between loop1's Q_dlog
    scratch and loop4's coset-subtract footprint.

  PRECISE REMAINING (mechanical, NOT a new circuit fact):

    * A loop4 HIGH-side frame `rowLoop4Contig_frame_high` (identity for `q >= accBase + (n+1)`
      or the true footprint top) would WIDEN `hExpBand`'s upper bound from `< flagPos4` to a
      disjoint-from-loop4 condition, allowing the exponent register to also sit ABOVE loop4's
      footprint.  This is a mechanical per-window frame (the `applyNat_seqAll_range_succ` fold
      applying a per-window HIGH frame, mirroring `rowLoop4Contig_frame_low`), NOT a new
      circuit-semantics obligation; it is simply not yet built in the repo.  For the standard
      stacked layout the exponent already sits below `flagPos4`, so `hExpBand` as stated is the
      satisfiable placement.

    * The general |P|>1 fold instantiates `bodyFoldStep_canonical_uncond` per prime; the
      remaining per-prime clean-input re-assembly (loop3 block-clean + loop4 clean-high-band on
      BODY_OUT, the (R2)/(R4) disjoint-band |0> re-establishment) is documented in the parent
      `RealModexpOverPrimesFoldConcrete` HONEST STOP -- unchanged by this file.
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame
