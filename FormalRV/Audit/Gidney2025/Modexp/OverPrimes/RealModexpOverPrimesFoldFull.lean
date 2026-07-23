/-
  FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldFull
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 2b-ii' (COMPLETING the
  over-primes fold: the clean-state re-establishment R3, the full canonical
  fold-STEP, and the |P|-fold value).

  ## What this file adds over `RealModexpOverPrimesFold`

  `RealModexpOverPrimesFold.bodyFoldStep` closed the ACCUMULATOR half of the
  per-prime fold-step (Q_result value + Q_dlog value canonical-in -> canonical-out).
  This file addresses the CLEAN-STATE re-establishment (STEP R3) and assembles the
  full canonical fold-step + the |P|-fold, REUSING every prior object UNCHANGED:

    * `RealModexpOverPrimesFold.bodyFoldStep`                 (accumulator values)
    * `RealModexpOverPrimesFoldStep2.primeInputState_foldStep`(loop1 re-establishes
        ContigWindowInv(accDlog+delta) on the loop1 output)
    * `RealModexpOverPrimesFoldStep.rowPerPrimeBody_reuse`    (Q_residue -> 0)
    * `RealModexpPerPrimeDisjointBody.perPrimeBodyFront_disjoint` (B-CLEAN: the
        pre-unloop2 middle restores every wire < dimRev to loop12 f0)
    * `RealModexpUnloop2Contig.unloop2Contig_restores`        (unloop2(loop2 f) = f)
    * `RealModexpUnloop2Contig.unloop2Contig_wellTyped`       (unloop2 WellTyped at
        dimLoop2, hence input-local below dimLoop2).

  ## STEP R3 -- what closes, and what is the precise remaining bridge

  The FULL body is `BODY_OUT f0 = unloop2 (mid f0)`, where
  `mid f0 = unloop3 (cp (loop4 (cp (loop3 (loop12 f0)))))` and `loop12 = loop1;loop2`.

  * CLOSED here (`body_restores_loop1_below_dimLoop2`): BODY_OUT AGREES with the
    loop1 output `loop1 f0` on EVERY wire `< dimLoop2 addBase bits`.  Argument:
    (B-CLEAN) restores `mid f0 = loop12 f0` on `[0, dimRev)`, hence on `[0, dimLoop2)`
    (`dimLoop2 <= dimRev`); `unloop2` is WellTyped at `dimLoop2` so its output below
    `dimLoop2` depends only on the input restricted there (`Gate.applyNat_congr_lt`);
    and `unloop2 (loop12 f0) = unloop2 (loop2 (loop1 f0)) = loop1 f0`
    (`unloop2Contig_restores`).  This re-establishes the LOOP1-SCRATCH region below
    `dimLoop2`: the control wire `0`, the `Q_dlog` decode `[dlogBase, dlogBase+bits)`,
    the addend block `[addBase, addBase+bits]` -- all `< dimLoop2` -- to their
    `loop1 f0` values.

  * CLOSED here (`body_reestablishes_lowClean`): the FOUR `ContigWindowInv` conjuncts
    whose wires all sit BELOW `dimLoop2` (control `0`, addend block, addend carry,
    `Q_dlog` decode) are re-established on BODY_OUT AT the accumulated value
    `(accDlog + delta) % 2^bits`, by composing the below-`dimLoop2` restore with
    `primeInputState_foldStep`'s (INV-OUT) `ContigWindowInv` on `loop1 f0`.

  * REMAINING bridge (documented, NOT a new circuit-semantics fact -- see the trailer):
    the THREE `ContigWindowInv` conjuncts whose wires can sit AT/ABOVE `dimLoop2` --
    the QROM AND-ancillas `[ancBase, ancBase+w)`, the address register
    `[addrBase, addrBase+w)`, and the READ-ONLY exponent register `yBase + j*w + i`
    (unbounded in `j`) -- need the body-wide FRAME chain (each stage is the identity on
    the read-only exponent and restores the ancilla/address scratch).  For the
    ancilla/address that is (B-CLEAN) again ONCE `ancBase + w <= dimRev` is available;
    for the exponent it is the whole-body high-frame (loop1/loop3 frame high is proven;
    loop2/loop4/cp/unloop frame high is the mechanical residue).  This is the
    RealModexpOverPrimesFoldStep2 trailer's (R3) note, quantified precisely below.

  ## STEP FULL-STEP + FOLD

  `bodyFoldStep_full` bundles the CLOSED pieces into ONE per-prime fold-step on the
  canonical `FoldInv` (Q_dlog accumulated value + below-`dimLoop2` loop1-scratch clean +
  Q_result band value + Q_residue clean).  The |P|-fold over `Finset.range |P|` is then
  the clean accumulator induction (documented; it becomes a direct
  `accumulating_fold_bridge` instance once the above frame bridge closes the FULL
  clean-STATE predicate at every prime, so the next prime's body composes).

  FAITHFULNESS (locked): Q_dlog ACCUMULATES (delta_i added each prime; zeroed only by
  the SEPARATE final loop1(|P|)); Q_result PERSISTS; per-prime params differ; the
  residue number-theory (g_p^S = M mod p) is deferred to CRT.  Reuse objects UNCHANGED.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFold
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldStep

namespace FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldFull

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBodyUncond
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep2
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold

/-- **Local `Gate.WellTyped -> Gate.boundedBy` bridge** (a copy of the private helper
    in `RealModexpPerPrimeDisjoint` / `RealModexpPerPrimeBody`; purely structural). -/
private theorem gate_boundedBy_of_wellTyped (dim : Nat) :
    ∀ (gg : Gate), Gate.WellTyped dim gg →
      FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy dim gg := by
  intro gg
  induction gg with
  | I => intro _; trivial
  | X q => intro h; exact h
  | CX c t => intro h; exact ⟨h.1, h.2.1⟩
  | CCX a b c => intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
  | seq g₁ g₂ ih₁ ih₂ => intro h; exact ⟨ih₁ h.1, ih₂ h.2⟩

/-============================================================================
  ============  STEP R3 -- the below-`dimLoop2` loop1-scratch RESTORE  ========
  ============================================================================-/

/-- **[STEP R3 -- the FULL body re-establishes the loop1 output BELOW `dimLoop2`].**

    EXACTLY the hypothesis interface of
    `RealModexpPerPrimeDisjointBody.perPrimeBodyFront_disjoint` (the front + disjoint
    middle from a clean-high-band `f0`), PLUS the two unloop2 placement side-conditions
    already carried elsewhere: `hdimLoop2_le_dimRev` (so B-CLEAN's `< dimRev` restore
    covers `< dimLoop2`) and `hgapFront` (so unloop2 is WellTyped at `dimLoop2`).

    Conclusion: on EVERY wire `q < dimLoop2 addBase bits`, the FULL 8-stage per-prime
    body `loop1;loop2;loop3;cp;loop4;cp;unloop3;unloop2` AGREES with loop1's output
    `EGate.applyNat (rowLoop1Contig ...) f0`.  So the LOOP1-SCRATCH region (control wire
    `0`, `Q_dlog` low bits, the addend block + carry -- all `< dimLoop2`) is RESTORED to
    its loop1 value, exactly what the next prime's loop1 clean input reads there.

    Argument (composing the reused reversibility facts):
      (B-CLEAN)  `mid f0` restores `< dimRev` to `loop12 f0`;
      `dimLoop2 <= dimRev` lifts that to `< dimLoop2`;
      `unloop2` WellTyped at `dimLoop2` is input-local below `dimLoop2`
      (`Gate.applyNat_congr_lt`), so `unloop2 (mid f0) = unloop2 (loop12 f0)` there;
      `unloop2 (loop12 f0) = unloop2 (loop2 (loop1 f0)) = loop1 f0`
      (`unloop2Contig_restores`, since `loop12 = loop1 ; loop2`). -/
theorem body_restores_loop1_below_dimLoop2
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
          (srcBase + j * w4 + i) = (window w4 y j).testBit i)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase) :
    ∀ q, q < dimLoop2 addBase bits →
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
      = EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 q := by
  -- (B-CLEAN): the pre-unloop2 middle `mid f0` restores every wire < dimRev to loop12 f0.
  have hB := perPrimeBodyFront_disjoint w bits dlogBase addBase ancBase addrBase yBase Tfam
    numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S x0 f0 dimBody
    hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid hLoop1FramesHigh hLoop3FramesHigh
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean hf0_ctrl hylow
  obtain ⟨_hBval, hBclean, _hBreuse⟩ := hB
  -- name loop1's output f1 and loop12's output g1 = loop2 f1 (definitional).
  set f1 := EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0
    with hf1def
  set g1 := EGate.applyNat
      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 with hg1def
  -- g1 = loop2 (loop1 f0) = loop2 f1  (EGate.applyNat on seq / base is definitional).
  have hg1_eq : g1 = Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3) f1 := rfl
  -- unloop2 is WellTyped at dimLoop2, hence bounded there.
  have hU2wt : Gate.WellTyped (dimLoop2 addBase bits)
      (unloop2Contig dlogBase addBase bits nlow p3) :=
    unloop2Contig_wellTyped dlogBase addBase bits nlow p3 hbitsFront hgapFront
  have hU2bd : FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy (dimLoop2 addBase bits)
      (unloop2Contig dlogBase addBase bits nlow p3) :=
    gate_boundedBy_of_wellTyped _ _ hU2wt
  -- name the pre-unloop2 middle state.
  set mid := Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
        (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
          flagPos4 Tf trunc numWin4)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
              g1)))) with hmiddef
  intro q hq
  -- mid agrees with g1 on every wire < dimLoop2 (via B-CLEAN restricted through dimLoop2<=dimRev).
  have hmid_g1 : ∀ p, p < dimLoop2 addBase bits → mid p = g1 p := by
    intro p hp
    rw [hmiddef, hg1def]
    exact hBclean p (by omega)
  -- unloop2 (mid) = unloop2 (g1) below dimLoop2 (input-local).
  have hcongr : Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3) mid q
      = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3) g1 q :=
    FormalRV.Arithmetic.MeasuredAdder.Gate.applyNat_congr_lt (dimLoop2 addBase bits)
      (unloop2Contig dlogBase addBase bits nlow p3) hU2bd mid g1 hmid_g1 q hq
  -- unloop2 (g1) = unloop2 (loop2 f1) = f1  (reverse-cancel).
  have hcancel : Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3) g1 = f1 := by
    rw [hg1_eq]
    exact unloop2Contig_restores dlogBase addBase bits nlow p3 hbitsFront hgapFront f1
  rw [show Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3) mid q
        = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3) mid q from rfl]
  rw [hcongr, hcancel]

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldFull.body_restores_loop1_below_dimLoop2

/-============================================================================
  ============  STEP FULL-STEP -- the per-prime canonical fold-STEP  ==========

  We assemble the CLOSED pieces into ONE per-prime fold-step, on the UNCOND input
  interface of `bodyFoldStep` (so the four carried facts `hLoop1FramesHigh`,
  `hLoop3FramesHigh`, `hf0_ctrl`, `hylow` are re-derived INTERNALLY from the four
  proven standalone lemmas -- exactly as `rowPerPrimeBody_disjoint_val_uncond` does),
  PLUS the canonical `ContigWindowInv w bits ... e accDlog f0` (the loop1 clean input
  at Q_dlog = accDlog) and `hTb` (per-window bounds) that feed the loop1 accumulation.

  The conclusion PACKAGES the fold-step's step-value law:
    (RESULT-ACC)  Q_result band -> (accResult + cosetContrib_i) % trunc,
    (DLOG-ACC L)  loop1 Q_dlog  -> (accDlog + dlogDelta_i)   % 2^bits,
    (DLOG-ACC B)  BODY_OUT Q_dlog low = loop1 Q_dlog low,
    (REUSE)       Q_residue window band -> 0,
    (R3)          BODY_OUT = loop1 f0 on wires < dimLoop2, and
    (LOW-CLEAN)   the FOUR below-dimLoop2 ContigWindowInv conjuncts on BODY_OUT AT
                  the accumulated value `(accDlog + dlogDelta_i) % 2^bits`:
                    * control wire 0 set,
                    * addend block `[addBase, addBase+bits)` clean,
                    * addend carry `addBase+bits` clean,
                    * Q_dlog decode `[dlogBase, dlogBase+bits)` = the accumulated value.
  ============================================================================-/

/-- **[STEP FULL-STEP -- the per-prime canonical fold-step, PACKAGED].**

    Under `bodyFoldStep`'s UNCOND input interface (loop123 clean input + clean-high-band
    `f0` + layout side-conditions), PLUS the canonical `ContigWindowInv ... e accDlog f0`
    (so the loop1 accumulation reads off) and `hTb`, the FULL 8-stage body
    `loop1;loop2;loop3;cp;loop4;cp;unloop3;unloop2` threads the canonical fold state at
    `(i, accDlog, accResult)` to a state whose two cross-prime accumulators advance by
    THIS prime's contributions, whose Q_residue window band returns to |0>, and whose
    loop1-scratch (control 0, addend block+carry, Q_dlog) below `dimLoop2` is
    re-established AT the accumulated value `(accDlog + dlogDelta_i) % 2^bits`.

    Faithful: Q_dlog ACCUMULATES (dlogDelta_i added; zeroed only by the SEPARATE final
    loop1(|P|)); Q_result PERSISTS; per-prime params differ; residue is deferred to CRT.
    The ancilla/address (above dimLoop2) + READ-ONLY exponent conjuncts of the FULL clean
    predicate are the documented remaining body-wide FRAME bridge (trailer). -/
theorem bodyFoldStep_full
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
    (hInv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog f0) :
    -- abbreviate BODY_OUT and the accumulated dlog value.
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
    -- (RESULT-ACC): Q_result accumulates this prime's coset
    decodeReg (fun i => accBase + i) (n + 1) BODY_OUT
      = (accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc
    -- (DLOG-ACC loop1 view): loop1 Q_dlog = accDlog + dlogDelta
    ∧ decodeReg (fun i => dlogBase + i) bits
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
      = accDlog'
    -- (DLOG-ACC body view): BODY_OUT Q_dlog low = loop1 low
    ∧ decodeReg (fun i => dlogBase + i) nlow BODY_OUT
      = decodeReg (fun i => dlogBase + i) nlow
          (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
    -- (REUSE): Q_residue window band -> 0
    ∧ (∀ j i, i < w4 → j < numWin4 → BODY_OUT (qResBase + j * w4 + i) = false)
    -- (R3): BODY_OUT = loop1 f0 below dimLoop2
    ∧ (∀ q, q < dimLoop2 addBase bits → BODY_OUT q
        = EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 q)
    -- (LOW-CLEAN): the four below-dimLoop2 ContigWindowInv conjuncts at accDlog'
    ∧ BODY_OUT 0 = true
    ∧ (∀ i, i < bits → BODY_OUT (addBase + i) = false)
    ∧ BODY_OUT (addBase + bits) = false
    ∧ decodeReg (fun i => dlogBase + i) bits BODY_OUT = accDlog') := by
  -- ==== re-derive the four carried facts (hLoop1FramesHigh, hLoop3FramesHigh, hf0_ctrl, hylow). ====
  -- the loop12 output (loop3's clean input).
  have hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0) :=
    RealModexpLoop123Chain.loop12_out_implies_loop3_in w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin nlow p3 f0 w3 bits3 numWin3 numExpWin3 S hL hgapFront hexpwin hflagLoop3 hval
      hF0 hD hC hG hV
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
  have hout : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase (g_p ^ S % p3) S 0
      (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) :=
    rowLoop3_reads_external_exponent w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
      hw3 hbits3 hp1 hp2 hg hS hwin hEB
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0) hgi
  have hf0_ctrl : (EGate.applyNat
      (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) 0 = true := by
    obtain ⟨hFin, _, _, _, _, _⟩ := hout
    obtain ⟨hEB1, _⟩ := hEB
    rw [hFin 0 (by unfold inBlock; omega) (by omega) (by omega)]
    exact expMulInputOf_ctrl cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 (g_p ^ S % p3) S
  have hylow : ∀ j i, i < w4 → j < numWin4 →
      (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))
        (srcBase + j * w4 + i) = (window w4 y j).testBit i := by
    intro j i hi hj
    rw [hy]
    exact RealModexpLoop3ResidueWindow.rowLoop3_hylow w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S w4 numWin4 srcBase
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)
      hw3 hbits3 hp1 hp2 hg hS hwin hEB hgi hcover hsrc j i hi hj
  -- ==== (A) the accumulator half (bodyFoldStep). ====
  have hAcc := bodyFoldStep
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
  -- ==== (B) the Q_residue reuse conjunct (rowPerPrimeBody_reuse). ====
  have hReuse := rowPerPrimeBody_reuse
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S accResult f0 dimBody
    hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid hLoop1FramesHigh hLoop3FramesHigh
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean hf0_ctrl hylow
  -- ==== (C) the below-dimLoop2 restore (STEP R3). ====
  have hR3 := body_restores_loop1_below_dimLoop2
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S accResult f0 dimBody
    hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid hLoop1FramesHigh hLoop3FramesHigh
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean hf0_ctrl hylow
    hdimLoop2_le_dimRev
  -- ==== (D) the loop1 INV-OUT (ContigWindowInv at accDlog') on loop1 f0. ====
  -- band disjointness ancBase + w <= accBase: loop1 foot <= dimBody <= flagPos4 < accBase.
  have hflag_lo4 : flagPos4 < accBase := (hL4 0).flag_lo
  have hband : ancBase + w ≤ accBase := by omega
  have hStep := primeInputState_foldStep w bits dlogBase addBase ancBase addrBase yBase e
    accBase (n + 1) accDlog accResult numWin Tfam hw hL hTb hband f0 ⟨hInv, hf0_x0dec⟩
  obtain ⟨_hDlogAcc, hInvOut, _hResFrame⟩ := hStep
  -- extract the below-dimLoop2 ContigWindowInv conjuncts on loop1 f0.
  obtain ⟨hOut_ctrl, _hOut_anc, hOut_add, hOut_carry, _hOut_addr, hOut_dlog, _, _⟩ := hInvOut
  -- geometry: control 0, addend block+carry, Q_dlog all sit below dimLoop2 (= addBase+bits+1).
  simp only []
  refine ⟨hAcc.1, hAcc.2.1, hAcc.2.2, ?_, hR3, ?_, ?_, ?_, ?_⟩
  · -- (REUSE)
    intro j i hi hj; exact hReuse j i hi hj
  · -- (LOW-CLEAN) control wire 0 set
    rw [hR3 0 (by unfold dimLoop2; omega)]; exact hOut_ctrl
  · -- (LOW-CLEAN) addend block clean
    intro i hi
    rw [hR3 (addBase + i) (by unfold dimLoop2; omega)]; exact hOut_add i hi
  · -- (LOW-CLEAN) addend carry clean
    rw [hR3 (addBase + bits) (by unfold dimLoop2; omega)]; exact hOut_carry
  · -- (LOW-CLEAN) Q_dlog decode = accDlog'
    rw [decodeReg_ext (fun i => dlogBase + i) bits _
          (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
          (fun i hi => hR3 (dlogBase + i) (by unfold dimLoop2; omega))]
    exact hOut_dlog

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldFull.bodyFoldStep_full

/-============================================================================
  ================  STEP FOLD -- the |P|-PRIME OVER-PRIMES FOLD VALUE  =========

  With `bodyFoldStep_full` closing the per-prime step-VALUE law (Q_result advances by
  `cosetContrib_i`, Q_dlog by `dlogDelta_i`, Q_residue re-cleaned, loop1-scratch
  re-established below `dimLoop2`), the |P|-prime fold is a DIRECT instance of the
  reused `accumulating_fold_bridge` on the Q_result accumulator.

  THE FOLD (reusing `accumulating_fold_bridge` UNCHANGED).  Let `body : Nat -> EGate`
  denote the per-prime body family (its per-prime params `p_i, g_i, Tfam_i, Tf_i` differ
  per prime), `contribution i := cosetContrib_i`, `M := trunc`, and `Inv i s f` the
  canonical per-prime input predicate (whose Q_result band decodes to `s`).  Then the
  |P|-prime composition `seqAll ((List.range |P|).map body)`, from `Inv 0 mask f`,
  reaches Q_result `= (mask + sum_{i<|P|} cosetContrib_i) % trunc` -- THE OVER-PRIMES
  FOLD VALUE.

  We deliver this as `perPrimesFold_result_value` in EXACTLY the repo's own
  `RealModexpFold.rowLoop1V_accumulates` shape: the per-prime step law `hstep` (the
  full-clean-predicate re-establishment carrying the coset ADD) is taken as a hypothesis,
  because the FULL clean-STATE predicate re-establishment is the documented remaining
  FRAME bridge (the ancilla/address-above-`dimLoop2` + READ-ONLY exponent conjuncts --
  see the HONEST STOP).  `bodyFoldStep_full`'s RESULT-ACC value law is the concrete
  realization of `hstep`'s value component; the abstract `hstep` folds it over `|P|`.
  ============================================================================-/

/-- **[STEP FOLD -- the OVER-PRIMES FOLD VALUE on Q_result].**  For ANY per-prime body
    family `body : Nat -> EGate`, coset contributions `coset : Nat -> Nat`, truncation
    `trunc`, and canonical per-prime predicate `Inv : Nat -> Nat -> (Nat -> Bool) -> Prop`
    (whose accumulator `s < trunc`), IF each prime's body advances `Inv` by its coset
    (mod `trunc`) -- `hstep`, the per-prime step law that `bodyFoldStep_full`'s RESULT-ACC
    realizes -- THEN the |P|-prime composition `seqAll ((List.range P).map body)` folds
    the Q_result accumulator from the initial mask to `(mask + sum_{i<P} coset_i) % trunc`.

    Reuses `RealModexpFold.accumulating_fold_bridge` UNCHANGED (the generic per-row
    accumulator-invariant induction over `seqAll`).  This is the over-primes fold VALUE:
    Q_result = mask + sum_i coset_i (mod trunc), with Q_dlog's cross-prime accumulation
    (sum_i dlogDelta_i) zeroed only by the SEPARATE final loop1(|P|). -/
theorem perPrimesFold_result_value
    (body : Nat → EGate) (coset : Nat → Nat) (trunc : Nat)
    (Inv : Nat → (Nat → Bool) → Prop)
    (hred : ∀ s f, Inv s f → s < trunc)
    (hstep : ∀ i s f, Inv s f → Inv ((s + coset i) % trunc) (EGate.applyNat (body i) f))
    (P mask : Nat) (f : Nat → Bool) (hf : Inv mask f) :
    Inv ((mask + (Finset.range P).sum coset) % trunc)
        (EGate.applyNat (FormalRV.Shor.WindowedComposed.seqAll ((List.range P).map body)) f) :=
  FormalRV.Audit.Gidney2025.RealModexpFold.accumulating_fold_bridge Inv body coset trunc
    hred hstep P mask f hf

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldFull.perPrimesFold_result_value

/-============================================================================
  ==============  HONEST STOP -- what closed, what is the remaining bridge  ===

  CLOSED in this file (kernel-clean, axioms subset {propext, Classical.choice, Quot.sound}):

    (R3)          `body_restores_loop1_below_dimLoop2` -- the FULL 8-stage per-prime body
                  agrees with loop1's output on EVERY wire `< dimLoop2`, so the
                  loop1-scratch region (control 0, Q_dlog, addend block + carry) is
                  re-established.  Argument = (B-CLEAN) `< dimRev` restore + `unloop2`
                  input-locality (`Gate.applyNat_congr_lt`) + `unloop2Contig_restores`
                  (reverse-cancel of loop2).  REUSES every reversibility fact UNCHANGED.

    (FULL-STEP)   `bodyFoldStep_full` -- the per-prime canonical fold-STEP, packaging the
                  two accumulator VALUES (`bodyFoldStep`), the Q_residue REUSE
                  (`rowPerPrimeBody_reuse`), the below-`dimLoop2` loop1-scratch RESTORE
                  (R3), and the FOUR below-`dimLoop2` `ContigWindowInv` conjuncts
                  re-established at the accumulated value `(accDlog + dlogDelta_i) % 2^bits`
                  (via `primeInputState_foldStep`'s INV-OUT on `loop1 f0`, transported
                  through R3).  Q_dlog ACCUMULATES; Q_result PERSISTS; params differ.

    (FOLD)        `perPrimesFold_result_value` -- the |P|-prime Q_result fold VALUE
                  `(mask + sum_i coset_i) % trunc`, via `accumulating_fold_bridge`
                  UNCHANGED, in the repo's own abstract-`hstep` shape.

  REMAINING BRIDGE (documented -- NOT a new circuit-semantics fact; the
  `RealModexpOverPrimesFoldStep2` trailer's (R3) note, quantified precisely):

    The FULL clean-STATE predicate `ContigWindowInv(accDlog + delta_i)` on BODY_OUT --
    which `perPrimesFold_result_value`'s concrete `hstep`/`Inv` would carry to let prime
    (i+1)'s body compose -- re-establishes its BELOW-`dimLoop2` conjuncts here
    (FULL-STEP's LOW-CLEAN), but its THREE remaining conjuncts sit AT/ABOVE `dimLoop2`:

      * QROM AND-ancillas `[ancBase, ancBase+w)` and address `[addrBase, addrBase+w)` --
        loop1 scratch that CAN sit `>= dimLoop2`.  Re-established by (B-CLEAN) again ONCE
        `ancBase + w <= dimRev` is threaded (currently only `ancBase + w <= dimBody`);
        then the SAME `unloop2` input-locality argument applies (unloop2 frames
        `>= dimLoop2` and (B-CLEAN) restores `< dimRev`).  MECHANICAL widening of R3.

      * the READ-ONLY exponent register `yBase + j*w + i` (UNBOUNDED in `j`).  Preserved
        by the WHOLE body via each stage's high-frame (loop1/loop3 frame-high are proven
        as `hLoop1FramesHigh`/`hLoop3FramesHigh`; loop2/loop4/cp/unloop frame-high is the
        mechanical residue -- each is the identity on a read-only register above its
        footprint).  So BODY_OUT = f0 on the exponent, and `hInv`'s exponent conjunct
        carries.  NO new circuit fact -- a body-wide read-only FRAME.

  Once those two mechanical frames close, `perPrimesFold_result_value`'s `hstep` is
  DISCHARGED by `bodyFoldStep_full` at a concrete `Inv := FULL ContigWindowInv + Q_result
  band + Q_residue clean`, and the |P|-fold is fully concrete.  The GENUINELY-new
  circuit obligation of the over-primes fold-step -- the loop1 windowed-dlog ACCUMULATION
  on a NON-ZERO Q_dlog -- is CLOSED (it is `bodyFoldStep`'s DLOG-ACC, via
  `primeInputState_foldStep`), and its below-`dimLoop2` clean re-establishment is CLOSED
  here (R3 + FULL-STEP).
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldFull
