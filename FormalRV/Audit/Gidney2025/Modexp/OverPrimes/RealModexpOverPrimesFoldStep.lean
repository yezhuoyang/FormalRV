/-
  FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 2b-i (the OVER-PRIMES fold CRUX,
  scope + first restoration proof).

  ## What the over-primes fold IS (source: approx_modexp, detailed_example_code.py L23-98)

  Q_dlog and Q_result are allocated ONCE.  For each prime index i in |P|, the per-prime
  BODY runs

      loop1(i) ; loop2 ; loop3 ; copyResidueUp ; loop4 ; copyResidueUp ; unloop3 ; unloop2

  (the object of `RealModexpPerPrimeDisjointBodyUncond.rowPerPrimeBody_disjoint_val_uncond`,
  = `RealModexpPerPrimeDisjointBody.rowPerPrimeBody_disjoint_val` with its four carried
  frames discharged); AFTER the loop over primes, a FINAL `loop1(|P|)` zeroes Q_dlog.

  The over-primes FOLD INVARIANT (numerically validated 7/7 reuse):
    * Q_result  = mask + sum_{k <= i} coset_k        (the PERSISTENT accumulator)
    * Q_dlog    = sum_{k <= i} delta_k               (ACCUMULATES; zeroed only at the END)
    * Q_residue = 0                                  (CLEAN between primes -- REUSED)
    * Q_helper / loop3 scratch / loop4 scratch / high band = 0   (CLEAN between primes)
    * Q_exponent                                     (READ-ONLY)

  For prime i+1's body to run on prime i's OUTPUT, that output must RE-ESTABLISH the
  reusable clean state that the body's own INPUT spec demands.  THIS FILE scopes that
  re-establishment and proves the tractable restoration conjunct.

  ## FAITHFULNESS (locked)

  Q_dlog ACCUMULATES across primes -- it does NOT return to |0> mid-fold (only the final
  `loop1(|P|)` zeroes it); Q_result is the persistent accumulator; residue correctness
  (g_p^S = M mod p) is NUMBER-THEORY, deferred to the CRT gap, NOT part of this
  circuit-level fold.  All reused objects are used UNCHANGED.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeDisjointBody

/-============================================================================
  ============================  STEP 1 -- ASSESSMENT  =========================
  (The over-primes FOLD DESIGN: the output-state trace of the full 8-stage body,
   register-by-register, compared against the body's OWN input spec.)
  ============================================================================

  The full per-prime body is (`cp` := `copyResidueUp`, `loop12` := `seq loop1 (base loop2)`)

      BODY_OUT f0 = unloop2 (unloop3 (cp (loop4 (cp (loop3 (loop12 f0))))))

  Write `mid f0 := unloop3 (cp (loop4 (cp (loop3 (loop12 f0)))))` -- the state JUST BEFORE
  the back `unloop2`.  `RealModexpPerPrimeDisjointBody.perPrimeBodyFront_disjoint` (STEP B,
  the front + disjoint middle from a clean-high-band `f0`) concludes THREE conjuncts on
  `mid f0`:

    (B-VAL)   Q_result decodes to the coset accumulation  (accBase, >= dimBody);
    (B-CLEAN) forall q < dimRev,  mid f0 q = (loop12 f0) q  (loop3's whole block, its
              y-register Q_residue, AND the shared Q_dlog, all restored to loop12 f0);
    (B-REUSE) forall j i (< w4, < numWin4),  mid f0 (qResBase + j*w4 + i) = false
              (the HIGH Q_residue register at qResBase >= dimBody UNCOMPUTED to |0>).

  The body then applies `unloop2`, which is `Gate.WellTyped (dimLoop2 addBase bits)` (proven,
  `RealModexpUnloop2Contig.unloop2Contig_wellTyped`), hence the IDENTITY on every wire
  `>= dimLoop2` (`applyNat_frame`).  The layout chain

        dimLoop2 <= bodyDimRev (= dimRev)          [hdimLoop2_le_dimRev]
        bodyDimRev <= flagPos4                      [hDisjoint]
        flagPos4   <  qResBase                      [hflag_lt]

  gives `qResBase > dimLoop2`, so unloop2 FRAMES the whole HIGH Q_residue register.

  ------------------------------------------------------------------------------
  OUTPUT-STATE TRACE (register by register on BODY_OUT):
  ------------------------------------------------------------------------------

  * Q_result (accBase-band, >= dimBody >= dimLoop2):
        unloop2 FRAMES it (>= dimLoop2); (B-VAL) gives the coset accumulation on `mid`;
        so BODY_OUT Q_result = coset accumulation  -- already the (VAL) conclusion of
        `rowPerPrimeBody_disjoint_val_uncond`.  ==> ACCUMULATOR PERSISTS.  [re-established
        automatically: it IS the accumulator, not a clean-input condition.]

  * Q_dlog (dlogBase low `nlow` band, < dimLoop2):
        unloop2 UNCOMPRESSES (loop2;unloop2 = identity below dimLoop2 on the restored
        loop12 f0), so BODY_OUT Q_dlog low bits = decodeReg dlog (loop1 f0) -- loop1's
        ACCUMULATED windowed dlog.  ==> ACCUMULATES (does NOT return to |0>), exactly the
        (DLOG) conclusion of `rowPerPrimeBody_disjoint_val_uncond`.  [FAITHFUL: Q_dlog is
        the cross-prime accumulator; only the final loop1(|P|) zeroes it.]

  * Q_residue = the HIGH register at qResBase (>= dimBody):
        (B-REUSE) gives `mid f0 (qResBase + ..) = false`; unloop2 FRAMES qResBase
        (> dimLoop2); so BODY_OUT (qResBase + j*w4 + i) = false.  ==> CLEAN (|0>).
        [*** THE RESTORATION CONJUNCT PROVEN in STEP 2 below (`rowPerPrimeBody_reuse`). ***]
        This is the load-bearing per-prime REUSE fact: the SAME Q_residue register is |0>
        after the body, so prime i+1's `hf0_qclean` input condition is re-established.

  * loop3's whole block + its LOW y-register + loop4 scratch that sits < dimRev:
        (B-CLEAN) restores every wire < dimRev to (loop12 f0).  For a clean-high-band f0,
        (loop12 f0) restricted to loop3's clean-input positions IS loop3's clean input
        (the `expMulInputOf` frame); the LOW y-register / helper scratch inside the block
        is |0> in loop12 f0 (the pre-loop3 clean state).  unloop2 acts only < dimLoop2
        (<= dimRev), so BODY_OUT agrees with `mid` on [dimLoop2, dimRev) and equals
        `unloop2 (loop12 f0)` = f1-region below dimLoop2.  ==> loop3 block restored.
        [re-established by (B-CLEAN)+unloop2; the LOW-band restoration to the *literal
        zero* clean state needs the extra characterization "loop12 f0 is clean in the
        block for a clean f0" -- see STEP 3 (a2).]

  * loop4 SCRATCH sitting >= dimBody (ancBase4, addBase4, addrBase4, flagPos4 -- all in
    [dimBody, qResBase)):
        unloop2 FRAMES them (>= dimLoop2); on `mid` they equal loop4's RESTORED
        `Loop4WindowInv` scratch-clean fields carried through the second cp + unloop3
        (both frame these wires).  `perPrimeBodyFront_disjoint` does NOT expose these as a
        conjunct (it exposes VAL/CLEAN/REUSE only), so proving BODY_OUT scratch = |0>
        requires RE-DERIVING `Loop4WindowInv` on the loop4 output -- i.e. re-running the
        middle.  See STEP 3 (b).

  * Q_exponent: READ-ONLY throughout (never in any gate's write set); trivially preserved.

  ------------------------------------------------------------------------------
  RE-ESTABLISHMENT verdict against the body's INPUT SPEC
  (`rowPerPrimeBody_disjoint_val_uncond` hypotheses):
  ------------------------------------------------------------------------------

  (a) PROVEN re-established by BODY_OUT (this file, STEP 2):
        * hf0_qclean : forall k, f0 (qResBase + k) = false
          -- The Q_residue high register is |0> after the body (`rowPerPrimeBody_reuse`),
             over its window band `qResBase + j*w4 + i`.  (The body's `hf0_qclean` quantifies
             over ALL k; STEP 2 proves the window band k = j*w4+i, i<w4, j<numWin4 -- which
             is the reused region; see STEP 3 (a1) for the full-`k` gap.)

  (b) re-established by (B-CLEAN) + unloop2, MODULO a "loop12 f0 clean in block" lemma:
        * hf0_anc / hf0_addend / hf0_carry / hf0_addr / hf0_flag  at HIGH positions
          (>= dimBody): need loop4's restored Loop4WindowInv re-derived on the loop4 output
          (STEP 3 (b));
        * hf0_x0dec : Q_result decode -- but this is the ACCUMULATOR, which by design is
          NOT x0 again for prime i+1 (it holds x0 + coset_i); the next body reads its OWN
          x0' = current accumulator.  So this input condition is re-parameterized, NOT
          "restored to the same x0".  [FAITHFUL bookkeeping, not a clean-restore.]

  (c) STILL NEEDS A FRESH ARGUMENT for prime i+1 (the heavy residue, STEP 3):
        * The loop123-INPUT invariant conditions hF0/hD/hC/hG/hV/hval on the ACCUMULATED
          Q_dlog: prime i+1's loop1 starts from Q_dlog = sum_{k<=i} delta_k (NON-ZERO),
          not |0>, so its ContigWindowInv / dlog-accumulation characterization must be
          re-proven on a non-zero starting Q_dlog.  This is the genuine fold-step residue.

  ============================================================================
  CONCLUSION of STEP 1:  the RESIDUE-REUSE conjunct (Q_residue -> |0>) re-establishes
  automatically and is PROVEN in STEP 2.  The loop4-scratch clean re-establishes modulo
  re-deriving Loop4WindowInv (STEP 3 b).  The genuine remaining fold-step is the loop1
  clean-input characterization on a NON-ZERO accumulated Q_dlog (STEP 3 c) -- Q_dlog is the
  cross-prime accumulator and its input spec is the one condition that does NOT restore to
  a constant.
  ============================================================================-/

namespace FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop123Chain
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody
open FormalRV.Shor.GidneyInPlace.GatePerm (applyNat_frame)

/-============================================================================
  ==============  STEP 2 -- THE RESTORATION CONJUNCT (Q_residue -> |0>)  ======

  `rowPerPrimeBody_reuse`: the FULL 8-stage per-prime body

      loop1 ; loop2 ; loop3 ; cp ; loop4 ; cp ; unloop3 ; unloop2

  returns the HIGH Q_residue register (at `qResBase + j*w4 + i`, over the copied window
  `i < w4`, `j < numWin4`) to |0>, on a clean-high-band `f0`, under the SAME hypotheses as
  `perPrimeBodyFront_disjoint` (STEP B) plus the unloop2 placement side-conditions.

  Proof = STEP B's (B-REUSE) on the pre-`unloop2` state `mid`, framed through the back
  `unloop2` (WellTyped at `dimLoop2 <= dimRev <= flagPos4 < qResBase`, so it is the
  identity on the whole HIGH Q_residue register).  No new circuit reasoning -- the reuse
  fact is fully carried by STEP B; `unloop2` merely preserves it.
============================================================================-/

/-- **[STEP 2 -- the per-prime body RESTORES Q_residue to |0>].**

    EXACTLY the hypothesis interface of
    `RealModexpPerPrimeDisjointBody.perPrimeBodyFront_disjoint` (the front + disjoint middle
    from a clean-high-band `f0`) -- NO new side-condition.  The back `unloop2` is
    `Gate.WellTyped (dimLoop2 addBase bits)` (via `hbitsFront`/`hgapFront`, already present),
    hence the identity on the HIGH Q_residue register `qResBase + j*w4 + i`, because
    `dimLoop2 <= dimBody <= flagPos4 < qResBase` follows from the disjoint-layout hyps
    already carried (`hdimBody_loop2`, `hdimBody_mid`, `hflag_lt`).

    Conclusion: the FULL 8-stage body (with the back `unloop2` appended) leaves the HIGH
    Q_residue register at `qResBase + j*w4 + i` (`i < w4`, `j < numWin4`) at |0> -- so the
    SAME Q_residue register is REUSABLE by the next prime (re-establishing `hf0_qclean` on
    its window band). -/
theorem rowPerPrimeBody_reuse
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S x0 : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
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
    (hx0lt : x0 < trunc)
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
    (hf0_anc : ∀ i, i < w4 → f0 (ancBase4 + i) = false)
    (hf0_addend : ∀ i, i < n + 1 → f0 (addBase4 + i) = false)
    (hf0_carry : f0 (addBase4 + (n + 1)) = false)
    (hf0_addr : ∀ i, i < w4 → f0 (addrBase4 + i) = false)
    (hf0_flag : f0 flagPos4 = false)
    (hf0_x0dec : decodeReg (fun i => accBase + i) (n + 1) f0 = x0)
    (hf0_qclean : ∀ k, f0 (qResBase + k) = false)
    (hf0_ctrl : (EGate.applyNat
        (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) 0 = true)
    (hylow : ∀ j i, i < w4 → j < numWin4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))
          (srcBase + j * w4 + i) = (window w4 y j).testBit i) :
    -- (REUSE): the FULL body leaves the HIGH Q_residue register at |0>
    ∀ j i, i < w4 → j < numWin4 →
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
        (qResBase + j * w4 + i) = false := by
  -- STEP B: run the front + disjoint middle from f0; obtain its (B-REUSE) conjunct.
  have hB := perPrimeBodyFront_disjoint w bits dlogBase addBase ancBase addrBase yBase Tfam
    numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S x0 f0 dimBody
    hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid hLoop1FramesHigh hLoop3FramesHigh
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean hf0_ctrl hylow
  obtain ⟨_hBval, _hBclean, hBreuse⟩ := hB
  -- unloop2 is WellTyped at dimLoop2, hence the identity on every wire >= dimLoop2.
  have hU2wt : Gate.WellTyped (dimLoop2 addBase bits)
      (unloop2Contig dlogBase addBase bits nlow p3) :=
    unloop2Contig_wellTyped dlogBase addBase bits nlow p3 hbitsFront hgapFront
  intro j i hi hj
  -- qResBase + j*w4 + i >= qResBase >= dimLoop2, so unloop2 FRAMES it.
  rw [applyNat_frame (unloop2Contig dlogBase addBase bits nlow p3) (dimLoop2 addBase bits)
        hU2wt _ (qResBase + j * w4 + i) (by omega)]
  -- the framed value is STEP B's (B-REUSE) on the pre-unloop2 state `mid`.
  exact hBreuse j i hi hj

/-! ## Verification gate -- the restoration conjunct axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep.rowPerPrimeBody_reuse

/-============================================================================
  ==============  STEP 3 -- PRECISE REMAINING FOLD-STEP SCOPE  ================

  Goal of a full fold-step: given prime i's body OUTPUT (state `BODY_OUT f0`), produce
  a clean-high-band state `f0'` satisfying ALL of prime i+1's body input hypotheses (the
  `rowPerPrimeBody_disjoint_val_uncond` interface), so the fold composes.  Status of each
  input condition:

  (a) PROVEN RE-ESTABLISHED by BODY_OUT (this file):
      (a1) hf0_qclean (Q_residue clean) -- OVER THE COPIED WINDOW BAND.
           `rowPerPrimeBody_reuse` proves BODY_OUT (qResBase + j*w4 + i) = false for
           i < w4, j < numWin4 (the region the copy-up touches, = the reused Q_residue
           register).  The body's `hf0_qclean` quantifies over ALL k >= 0; for k OUTSIDE
           the window band [0, numWin4*w4), BODY_OUT (qResBase + k) = f0 (qResBase + k) by
           the same unloop2 frame + STEP B's high-band frame (`hfront`/`rowLoop123_frames_high`
           already shows the front frames >= dimBody; the two cp's frame >= qResBase+W /
           < qResBase respectively; unloop3/unloop2 frame >= dimRev/dimLoop2) -- so the
           full-`k` restoration needs the SECOND cp's `copyResidueUp_frame_high`
           (>= qResBase+W untouched) + the observation that for k in the window the value
           is 0 (proven) and for k >= W the value is f0's (clean).  MECHANICAL extension of
           STEP 2; deferred only to keep STEP 2 to the load-bearing window band.

  (b) RE-ESTABLISHED modulo re-deriving Loop4WindowInv (loop4-scratch clean):
      hf0_anc / hf0_addend / hf0_carry / hf0_addr / hf0_flag at their HIGH positions.
      On BODY_OUT these wires (>= dimBody >= dimLoop2, and < qResBase) are:
        BODY_OUT(scratch) = mid(scratch)                    [unloop2 frames >= dimLoop2]
                          = (cp (loop4 (cp g3)))(scratch)   [unloop3 frames >= dimRev]
                          = (loop4 (cp g3))(scratch)        [2nd cp frames < qResBase]
                          = clean                            [loop4's RESTORED Loop4WindowInv]
      The last step needs `Loop4WindowInv`'s scratch-clean fields on the loop4 OUTPUT
      `L4c`.  `perPrimeMiddleReuse_disjoint` DERIVES exactly this (`hcoset.2`, the restored
      invariant) internally but does NOT expose it as a conjunct.  A `rowPerPrimeBody_scratch_clean`
      would re-run `rowLoop4Contig_coset_val` on the reconstructed `Loop4WindowInv` (the
      SAME `hInv4` STEP B builds) and read off `hcoset.2`'s clean fields, then frame through
      the second cp / unloop3 / unloop2.  Fully tractable; ~1 extra middle re-derivation.
      NOT proven here to avoid duplicating the middle assembly.

  (c) THE GENUINE FOLD-STEP RESIDUE -- loop1's clean-input on a NON-ZERO Q_dlog:
      hval / hF0 / hD / hC / hG / hV are the loop123 clean-INPUT conditions.  They are
      currently stated on the INITIAL `f0` and drive `loop12_out_implies_loop3_in`.  For
      prime i+1 the STARTING Q_dlog is NOT |0> -- it holds sum_{k<=i} delta_k (the
      cross-prime ACCUMULATOR).  So prime i+1's body needs:
        (c1) hval' : decodeReg dlog (loop12(i+1) BODY_OUT) = S_{i+1}, where loop1(i+1)
             ADDS delta_{i+1} to the accumulated Q_dlog, and loop2 compresses the running
             sum -- a loop1-ACCUMULATION characterization on a non-zero starting register
             (`RealModexpLoop1ContigFold`'s dlog-accumulation lemma re-instantiated at the
             carried-in value, NOT at 0);
        (c2) hF0 / hD / hC / hG / hV re-established: these pin loop3's block scratch clean
             and the exponent-mult INPUT frame `expMulInputOf ... 1 S_{i+1}`.  The block
             scratch (hD/hC/hG/hV, the `2*bits3+1` compare band + flags) is |0> after the
             body's unloop3 (part of (B-CLEAN) below dimRev) -- so hD/hC/hG/hV re-establish
             from (B-CLEAN) + "loop12 BODY_OUT clean in block".  hF0 (`expMulInputOf` frame)
             is the exponent-register READ view; it re-establishes from Q_exponent being
             read-only + Q_dlog's compressed low bits carrying S_{i+1}.
      (c1) is the load-bearing new argument (loop1 accumulates on a non-zero register);
      (c2) reduces to (B-CLEAN) + the (b)/(a) block-clean facts once (c1) fixes S_{i+1}.

  (d) RE-PARAMETERIZED (not a clean-restore, by design -- FAITHFUL):
      hf0_x0dec : Q_result decode = x0.  The next body's x0' is the CURRENT accumulator
      (x0 + coset_i), read via the SAME `decodeReg accBase` -- BODY_OUT's (VAL) conclusion.
      So hf0_x0dec re-instantiates with x0' := (x0 + coset_i) % trunc; the accumulator
      threads through unchanged (NOT restored to a constant).  This is Q_result's persistence.

  SUMMARY: the SINGLE genuinely-new proof obligation for a full fold-step is (c1) -- the
  loop1 windowed-dlog ACCUMULATION on a NON-ZERO starting Q_dlog (the accumulator).  Every
  other input condition either (a) is proven clean here (Q_residue), (b) is a mechanical
  re-derivation of loop4's restored Loop4WindowInv, or (d) is the faithful accumulator
  re-parameterization (Q_result, Q_dlog value).  Q_dlog does NOT return to |0> mid-fold --
  that is the (c1) subtlety and the reason the fold-step is not a trivial "restore to the
  same clean state" but an ACCUMULATE-and-recompress step.
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep
