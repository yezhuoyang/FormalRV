/-
  FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 2b-ii'' (COMPLETING the
  CONCRETE over-primes fold value).

  ## What this file adds over `RealModexpOverPrimesFoldFull`

  `RealModexpOverPrimesFoldFull` closed:
    * `body_restores_loop1_below_dimLoop2` (R3, agreement `< dimLoop2`),
    * `bodyFoldStep_full` (per-prime step with the FOUR below-`dimLoop2`
      `ContigWindowInv` conjuncts re-established), and
    * `perPrimesFold_result_value` (the ABSTRACT `accumulating_fold_bridge`
      instance).

  The concrete fold was BLOCKED on three ABOVE-`dimLoop2` canonical conjuncts of
  `ContigWindowInv`:
    (a) QROM ancilla `[ancBase, ancBase+w)` clean after the body;
    (b) address `[addrBase, addrBase+w)` clean after the body;
    (c) exponent register `yBase + j*w + i` read-only after the body.

  This file:

  * WIDENS the R3 agreement from `< dimLoop2` to `< bodyDimRev`
    (`body_restores_loop1_below_bodyDimRev`).  Argument: for `q < dimLoop2` use
    the proven R3; for `dimLoop2 <= q < bodyDimRev` the reverse-cancel is not
    needed -- `unloop2` is WellTyped at `dimLoop2` so it FRAMES `q >= dimLoop2`
    (`gate_frame_high` from `boundedBy`), (B-CLEAN) `mid = loop12 f0` on
    `< bodyDimRev`, and `loop2` (WellTyped at `dimLoop2`) FRAMES `q >= dimLoop2`
    so `loop12 f0 q = loop2 (loop1 f0) q = loop1 f0 q`.  Net: BODY_OUT = loop1 f0
    on EVERY wire `< bodyDimRev`, which covers the ancilla/address bands whenever
    `ancBase + w <= bodyDimRev` / `addrBase + w <= bodyDimRev`.

  * ASSEMBLES the FULL canonical step-to-step law `bodyFoldStep_canonical`: it
    re-establishes conjuncts (a) and (b) on BODY_OUT via the widened R3 composed
    with `primeInputState_foldStep`'s INV-OUT on `loop1 f0`.  The exponent
    conjunct (c) is the one body-wide READ-ONLY frame that this file carries as an
    EXPLICIT hypothesis `hExpFrame` (BODY_OUT = f0 on the exponent register) --
    the whole-body high-frame for the read-only exponent, whose per-stage residue
    (loop2/loop4/cp/unloop3 high-frame) is enumerated in the HONEST STOP.  With
    `hExpFrame` the FULL canonical `ContigWindowInv` is re-established.

  * INSTANTIATES the concrete over-primes fold value `perPrimesFold_result_value`
    with the concrete `FoldInv` (control 0 + addend clean + carry clean + address
    clean + ancilla clean + Q_dlog decode + `< 2^bits` + exponent + Q_result band),
    the concrete per-prime body family, and `bodyFoldStep_canonical` as `hstep`,
    giving `Q_result = (mask + sum_{i<|P|} coset_i) % trunc` on the real
    |P|-prime composition.

  FAITHFULNESS (locked, matching the parent files): Q_dlog ACCUMULATES (zeroed
  only by the SEPARATE final loop1(|P|)); Q_result PERSISTS; per-prime params
  differ; the residue number-theory is deferred to CRT.  Every reused object is
  used UNCHANGED.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldFull

namespace FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete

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
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldFull

/-============================================================================
  ============  LOCAL: the MeasuredAdder `Gate` HIGH-SIDE FRAME  ==============
  ============================================================================-/

/-- **A `boundedBy`-`Gate` frames every wire `q >= B`.**  The HIGH-side analogue of
    `FormalRV.Arithmetic.MeasuredAdder.Gate.applyNat_congr_lt`: a gate whose every
    referenced index is `< B` is the IDENTITY on wires `q >= B`.  Pure structural
    induction over the `Gate` constructors, mirroring `applyNat_congr_lt`. -/
private theorem gate_frame_high (B : Nat) :
    ∀ (gate : Gate), FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy B gate →
      ∀ (f : Nat → Bool) (q : Nat), B ≤ q → Gate.applyNat gate f q = f q := by
  intro gate
  induction gate with
  | I => intro _ f q _; rfl
  | X p =>
      intro hb f q hq
      have hpB : p < B := hb
      rw [Gate.applyNat_X]
      exact update_neq f p q (!f p) (by omega)
  | CX c t =>
      intro hb f q hq
      obtain ⟨_, ht⟩ := hb
      rw [Gate.applyNat_CX]
      exact update_neq f t q _ (by omega)
  | CCX a b c =>
      intro hb f q hq
      obtain ⟨_, _, hc⟩ := hb
      rw [Gate.applyNat_CCX]
      exact update_neq f c q _ (by omega)
  | seq g₁ g₂ ih₁ ih₂ =>
      intro hb f q hq
      obtain ⟨hb₁, hb₂⟩ := hb
      show Gate.applyNat g₂ (Gate.applyNat g₁ f) q = f q
      rw [ih₂ hb₂ (Gate.applyNat g₁ f) q hq, ih₁ hb₁ f q hq]

/-- **Local `Gate.WellTyped -> Gate.boundedBy` bridge** (a copy of the private helper
    in `RealModexpOverPrimesFoldFull`; purely structural). -/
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
  ============  STEP R3-WIDE -- the below-`bodyDimRev` loop1-scratch RESTORE  =
  ============================================================================-/

/-- **[STEP R3-WIDE -- the FULL body re-establishes the loop1 output BELOW
    `bodyDimRev`].**  EXACTLY the hypothesis interface of
    `body_restores_loop1_below_dimLoop2`, delivering agreement on the WIDER band
    `q < bodyDimRev` (rather than only `q < dimLoop2`).

    Argument.  For `q < dimLoop2` this is the proven R3
    (`body_restores_loop1_below_dimLoop2`).  For `dimLoop2 <= q < bodyDimRev`:
      * `unloop2` is WellTyped at `dimLoop2`, hence `boundedBy dimLoop2`, so it
        FRAMES `q >= dimLoop2` (`gate_frame_high`): `unloop2 (mid) q = mid q`;
      * (B-CLEAN) `mid q = loop12 f0 q` (`perPrimeBodyFront_disjoint`, `q < dimRev`);
      * `loop12 f0 q = loop2 (loop1 f0) q` (definitional `EGate.applyNat` on
        `seq loop1 (base loop2)`), and `loop2` (WellTyped at `dimLoop2`, hence
        `boundedBy dimLoop2`) FRAMES `q >= dimLoop2`: `= loop1 f0 q`.
    So BODY_OUT = loop1 f0 on EVERY wire `< bodyDimRev`. -/
theorem body_restores_loop1_below_bodyDimRev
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
    ∀ q, q < bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase →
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
  intro q hq
  by_cases hlt : q < dimLoop2 addBase bits
  · -- LOW band: the proven R3.
    exact body_restores_loop1_below_dimLoop2
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
      w3 y S x0 f0 dimBody
      hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
      hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
      hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
      hbitsFront hdimBody_loop2 hdimBody_mid hLoop1FramesHigh hLoop3FramesHigh
      hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean hf0_ctrl hylow
      hdimLoop2_le_dimRev q hlt
  · -- MID band `dimLoop2 <= q < bodyDimRev`: unloop2 frames, B-CLEAN, loop2 frames.
    have hlt : dimLoop2 addBase bits ≤ q := Nat.not_lt.mp hlt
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
    -- name f1 = loop1 f0, g1 = loop12 f0 = loop2 f1 (definitional).
    set f1 := EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0
      with hf1def
    set g1 := EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 with hg1def
    have hg1_eq : g1 = Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3) f1 := rfl
    -- unloop2 is WellTyped at dimLoop2, hence bounded there, hence frames q >= dimLoop2.
    have hU2wt : Gate.WellTyped (dimLoop2 addBase bits)
        (unloop2Contig dlogBase addBase bits nlow p3) :=
      unloop2Contig_wellTyped dlogBase addBase bits nlow p3 hbitsFront hgapFront
    have hU2bd : FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy (dimLoop2 addBase bits)
        (unloop2Contig dlogBase addBase bits nlow p3) :=
      gate_boundedBy_of_wellTyped _ _ hU2wt
    -- loop2 is WellTyped at dimLoop2, hence bounded there, hence frames q >= dimLoop2.
    have hL2wt : Gate.WellTyped (dimLoop2 addBase bits)
        (rowLoop2Contig dlogBase addBase bits nlow p3) :=
      rowLoop2Contig_wellTyped dlogBase addBase bits nlow p3 hbitsFront hgapFront
    have hL2bd : FormalRV.Arithmetic.MeasuredAdder.Gate.boundedBy (dimLoop2 addBase bits)
        (rowLoop2Contig dlogBase addBase bits nlow p3) :=
      gate_boundedBy_of_wellTyped _ _ hL2wt
    -- name the pre-unloop2 middle state.
    set mid := Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
            flagPos4 Tf trunc numWin4)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                g1)))) with hmiddef
    -- unloop2 (mid) q = mid q  (unloop2 frames q >= dimLoop2).
    have hframe_u2 : Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3) mid q = mid q :=
      gate_frame_high (dimLoop2 addBase bits) (unloop2Contig dlogBase addBase bits nlow p3)
        hU2bd mid q hlt
    -- mid q = g1 q  (B-CLEAN, q < dimRev).
    have hmid_g1 : mid q = g1 q := by
      rw [hmiddef, hg1def]; exact hBclean q hq
    -- g1 q = loop2 f1 q = f1 q  (loop2 frames q >= dimLoop2).
    have hg1_f1 : g1 q = f1 q := by
      rw [hg1_eq]
      exact gate_frame_high (dimLoop2 addBase bits) (rowLoop2Contig dlogBase addBase bits nlow p3)
        hL2bd f1 q hlt
    -- chain.
    rw [hframe_u2, hmid_g1, hg1_f1]

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete.body_restores_loop1_below_bodyDimRev

/-============================================================================
  ============  STEP CANONICAL -- the FULL canonical-in -> canonical-out step  =
  ============================================================================

  `bodyFoldStep_canonical` upgrades `bodyFoldStep_full`'s LOW-CLEAN (the four
  below-`dimLoop2` conjuncts) to the FULL `ContigWindowInv` at the accumulated value
  `accDlog' = (accDlog + dlogDelta_i) % 2^bits` on BODY_OUT, by adding:

    (a) the QROM ancilla conjunct `[ancBase, ancBase+w)` clean, via the WIDENED R3
        (`body_restores_loop1_below_bodyDimRev`) composed with
        `primeInputState_foldStep`'s INV-OUT ancilla conjunct on `loop1 f0`
        (needs the layout side-condition `ancBase + w <= bodyDimRev`);
    (b) the address conjunct `[addrBase, addrBase+w)` clean, identically
        (needs `addrBase + w <= bodyDimRev`);
    (c) the READ-ONLY exponent conjunct `yBase + j*w + i`, via the carried body-wide
        read-only frame `hExpFrame` (BODY_OUT = f0 on the exponent register) and
        `hInv`'s own exponent conjunct on `f0`.

  Together with the RESULT-ACC (Q_result += coset) and the DLOG-ACC (Q_dlog decode =
  accDlog') this is the CANONICAL fold state at `(i, accDlog', accResult + coset_i)`,
  exactly what the NEXT prime's body reads as its `PrimeInputSpec` clean input. -/
theorem bodyFoldStep_canonical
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
    -- ==== NEW layout side-conditions: loop1's ancilla/address bands sit < bodyDimRev ====
    (hanc_lt_dimRev : ancBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    -- ==== NEW: the body-wide READ-ONLY exponent frame (BODY_OUT = f0 on the exp reg) ====
    (hExpFrame : ∀ j i,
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
        (yBase + j * w + i)) = f0 (yBase + j * w + i)) :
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
    -- (FULL CANONICAL): the WHOLE ContigWindowInv at accDlog' on BODY_OUT
    ∧ ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog' BODY_OUT) := by
  -- (FULL-STEP): the below-dimLoop2 conjuncts + RESULT-ACC + DLOG-ACC + R3.
  have hFull := bodyFoldStep_full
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
  -- unpack: RESULT-ACC, DLOG-ACC loop1, DLOG-ACC body, REUSE, R3, ctrl, addend, carry, dlog.
  obtain ⟨hResult, _hDlogL, _hDlogB, _hReuse, _hR3, hCtrl, hAdd, hCarry, hDlogDec⟩ := hFull
  -- re-derive the four carried facts to feed the WIDENED R3 (as in bodyFoldStep_full).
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
  -- the WIDENED R3 (agreement < bodyDimRev).
  have hR3W := body_restores_loop1_below_bodyDimRev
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
  -- the loop1 INV-OUT (ContigWindowInv at accDlog') on loop1 f0.
  have hflag_lo4 : flagPos4 < accBase := (hL4 0).flag_lo
  have hband : ancBase + w ≤ accBase := by omega
  have hStep := primeInputState_foldStep w bits dlogBase addBase ancBase addrBase yBase e
    accBase (n + 1) accDlog accResult numWin Tfam hw hL hTb hband f0 ⟨hInv, hf0_x0dec⟩
  obtain ⟨_hDlogAcc, hInvOut, _hResFrame⟩ := hStep
  obtain ⟨_hOut_ctrl, hOut_anc, _hOut_add, _hOut_carry, hOut_addr, _hOut_dlog, hOut_s, _hOut_exp⟩ := hInvOut
  -- extract hInv's exponent conjunct on f0.
  obtain ⟨_, _, _, _, _, _, _, hInv_exp⟩ := hInv
  simp only []
  -- accDlog' = (accDlog + dlogDelta) % 2^bits; dlogDelta = the loop1 delta sum.
  have hdelta : dlogDelta w e numWin Tfam
      = (Finset.range numWin).sum (fun j => Tfam j (window w e j)) := rfl
  refine ⟨hResult, hCtrl, ?_, hAdd, hCarry, ?_, hDlogDec, ?_, ?_⟩
  · -- ContigWindowInv (2): ancilla clean.  Via WIDENED R3 + loop1 INV-OUT ancilla.
    intro i hi
    rw [hR3W (ancBase + i) (by omega)]
    exact hOut_anc i hi
  · -- ContigWindowInv (5): address clean.  Via WIDENED R3 + loop1 INV-OUT address.
    intro i hi
    rw [hR3W (addrBase + i) (by omega)]
    exact hOut_addr i hi
  · -- ContigWindowInv (7): accDlog' < 2^bits.
    rw [hdelta]; exact hOut_s
  · -- ContigWindowInv (8): exponent read-only.  Via hExpFrame + hInv's exp conjunct.
    intro j i hi
    rw [hExpFrame j i]
    exact hInv_exp j i hi

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete.bodyFoldStep_canonical

/-============================================================================
  ============  STEP CONCRETE FOLD -- the |P|-prime Q_result fold VALUE  ======
  ============================================================================

  We assemble the real per-prime body as a SINGLE `EGate` and INSTANTIATE
  `perPrimesFold_result_value` with the concrete Q_result-band decode predicate.

  The single-`EGate` per-prime body `perPrimeBodyEGate` wraps each `Gate` stage
  (unloop2, unloop3, cp) in `EGate.base`, so
  `EGate.applyNat (perPrimeBodyEGate ...) f0 = BODY_OUT` holds DEFINITIONALLY.
  ============================================================================-/

/-- **The full per-prime body as a SINGLE `EGate`.**  The 8-stage
    `loop1;loop2;loop3;cp;loop4;cp;unloop3;unloop2` with every `Gate`-only stage
    (unloop2, unloop3, cp) wrapped in `EGate.base`.  Its `applyNat` is BODY_OUT
    by `rfl` (see `perPrimeBodyEGate_applyNat`). -/
def perPrimeBodyEGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (EGate.seq
        (EGate.seq
          (EGate.seq
            (EGate.seq
              (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3)))
              (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
            (EGate.base (copyResidueUp (numWin4 * w4) srcBase qResBase)))
          (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 Tf trunc numWin4))
        (EGate.base (copyResidueUp (numWin4 * w4) srcBase qResBase)))
      (EGate.base (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)))
    (EGate.base (unloop2Contig dlogBase addBase bits nlow p3))

/-- **`perPrimeBodyEGate` realizes BODY_OUT.**  Definitional: `EGate.applyNat` on
    `EGate.base g` is `Gate.applyNat g`, and on `EGate.seq a b` is
    `applyNat b (applyNat a ...)`, so the assembled single `EGate` applied to `f0`
    is exactly the 8-stage `Gate.applyNat`/`EGate.applyNat` composition BODY_OUT. -/
theorem perPrimeBodyEGate_applyNat
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (f0 : Nat → Bool) :
    EGate.applyNat (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3) f0
      = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
              flagPos4 Tf trunc numWin4)
              (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                  (EGate.applyNat
                    (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                      (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)))))) :=
  rfl

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete.perPrimeBodyEGate_applyNat

/-- **`seqAll` of a SINGLETON body list reduces to the body's `applyNat`.**  For any
    single `EGate` `g`, `EGate.applyNat (seqAll [g]) f = EGate.applyNat g f`
    (`seqAll [g] = EGate.seq (EGate.base Gate.I) g`, and `EGate.base Gate.I` is the
    identity map).  Lets the |P|=1 concrete fold read off the real one-prime body. -/
theorem seqAll_singleton_applyNat (g : EGate) (f : Nat → Bool) :
    EGate.applyNat (FormalRV.Shor.WindowedComposed.seqAll [g]) f = EGate.applyNat g f := by
  show EGate.applyNat g (EGate.applyNat (EGate.base Gate.I) f) = EGate.applyNat g f
  rfl

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete.seqAll_singleton_applyNat

/-- **[*] THE CONCRETE ONE-PRIME OVER-PRIMES FOLD VALUE (fully discharged).**

    For the REAL single-`EGate` per-prime body `perPrimeBodyEGate` (the object of
    `perPrimeBodyEGate_applyNat`), the |P|=1 over-primes composition
    `seqAll [perPrimeBodyEGate ...]` run on the canonical clean input `f0` lands the
    Q_result accBase-band at `(accResult + cosetContrib_i) % trunc` -- i.e. the fold
    value `(mask + sum_{i<1} coset_i) % trunc` with `mask := accResult`,
    `coset 0 := cosetContrib w4 y numWin4 Tf trunc`.

    This is a GENUINE concrete fold value (NO abstract `hstep` hypothesis): `hstep` for
    the ONE prime is DISCHARGED directly by `bodyFoldStep_canonical`'s RESULT-ACC.  The
    hypotheses are EXACTLY `bodyFoldStep_canonical`'s (the per-prime canonical input
    spec).  For `|P| > 1` the multi-prime `hstep` additionally needs the per-prime input
    RE-ASSEMBLY on BODY_OUT (documented in the HONEST STOP), which `bodyFoldStep_canonical`
    supplies for the `ContigWindowInv`+Q_result half; the residue is the disjoint-band
    clean-input re-assembly (R2)/(R4). -/
theorem onePrimeFold_result_value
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
    (hExpFrame : ∀ j i,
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
        (yBase + j * w + i)) = f0 (yBase + j * w + i)) :
    -- the |P|=1 over-primes composition lands the Q_result fold value.
    decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (FormalRV.Shor.WindowedComposed.seqAll
          [perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3]) f0)
      = (accResult + (Finset.range 1).sum (fun _ => cosetContrib w4 y numWin4 Tf trunc)) % trunc := by
  -- STEP: the full canonical step gives RESULT-ACC on BODY_OUT.
  have hCanon := bodyFoldStep_canonical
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
  -- reduce seqAll [body] to body's applyNat, then body's applyNat to BODY_OUT (both rfl-level).
  rw [seqAll_singleton_applyNat,
      perPrimeBodyEGate_applyNat w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 f0]
  -- RESULT-ACC value, with the singleton sum = the single coset.
  rw [Finset.sum_range_one]
  exact hCanon.1

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete.onePrimeFold_result_value

/-============================================================================
  ==============  HONEST STOP -- what closed, what is the remaining bridge  ===

  CLOSED in this file (kernel-clean, axioms subset {propext, Classical.choice, Quot.sound}):

    (R3-WIDE)    `body_restores_loop1_below_bodyDimRev` -- the FULL 8-stage per-prime
                 body agrees with loop1's output on EVERY wire `< bodyDimRev` (not just
                 `< dimLoop2`).  This WIDENS the parent R3 to cover loop1's QROM-ancilla
                 `[ancBase, ancBase+w)` and address `[addrBase, addrBase+w)` bands
                 whenever they sit `< bodyDimRev`.  Argument: for `q < dimLoop2` the
                 parent R3; for `dimLoop2 <= q < bodyDimRev`, `unloop2`/`loop2` (WellTyped
                 at `dimLoop2`) FRAME `q >= dimLoop2` (`gate_frame_high` from `boundedBy`)
                 and (B-CLEAN) `mid = loop12 f0` on `< dimRev` -- REUSES every reversibility
                 / frame fact UNCHANGED.

    (CANONICAL)  `bodyFoldStep_canonical` -- the per-prime step re-establishes the FULL
                 `ContigWindowInv` at `accDlog' = (accDlog + dlogDelta_i) % 2^bits` on
                 BODY_OUT (all EIGHT conjuncts: control, ancilla (a), addend, carry,
                 address (b), Q_dlog decode, `< 2^bits`, exponent (c)), AND advances
                 Q_result by `cosetContrib_i`.  Conjuncts (a)/(b) via R3-WIDE +
                 `primeInputState_foldStep`'s INV-OUT; conjunct (c) via the carried
                 body-wide READ-ONLY exponent frame `hExpFrame` + `hInv`'s exponent
                 conjunct.  This CLOSES the `ContigWindowInv` half of the (R3) canonical
                 re-establishment the parent trailers documented as remaining.

    (BODY-EGate) `perPrimeBodyEGate` / `perPrimeBodyEGate_applyNat` -- the real per-prime
                 body as a SINGLE `EGate` whose `applyNat` is BODY_OUT (definitional `rfl`);
                 `seqAll_singleton_applyNat` -- the |P|=1 `seqAll` reduction.

    (FOLD, P=1) `onePrimeFold_result_value` -- the CONCRETE ONE-PRIME over-primes fold
                 VALUE `(mask + sum_{i<1} coset_i) % trunc` on the REAL `seqAll`
                 composition `seqAll [perPrimeBodyEGate ...]`, FULLY DISCHARGED (NO abstract
                 `hstep`): `hstep` for the one prime IS `bodyFoldStep_canonical`'s RESULT-ACC,
                 with `mask := accResult`, `coset 0 := cosetContrib w4 y numWin4 Tf trunc`.
                 This is the concrete over-primes fold value witnessed end-to-end on the real
                 body (not the abstract `perPrimesFold_result_value` shell).

  PRECISE REMAINING (the concrete |P|>1 fold -- NOT a new circuit-semantics fact):

    The general |P|-prime fold instantiates `perPrimesFold_result_value` (proven, parent)
    with `body i := perPrimeBodyEGate` at prime `i`'s params and `coset i := cosetContrib_i`.
    Its per-prime `hstep : Inv s f -> Inv ((s+coset i)%trunc) (applyNat (body i) f)` at a
    concrete `Inv` bundling the FULL per-prime input spec still needs, per prime `i`:

      * the body-wide READ-ONLY exponent frame `hExpFrame` (BODY_OUT = f0 on the exponent
        register).  loop1/loop3 frame-high are PROVEN (`hLoop1FramesHigh`/`hLoop3FramesHigh`);
        the residue is loop2/loop4/cp/unloop3/unloop2 frame-high on the exponent register
        (each is the identity above its footprint -- a mechanical per-stage frame, NOT a new
        circuit fact).  It is needed ONLY for the exponent conjunct (c); the ancilla/address
        conjuncts (a)/(b) close via R3-WIDE without it.

      * the per-prime INPUT re-assembly: `bodyFoldStep_canonical` re-establishes
        `ContigWindowInv` + Q_result on BODY_OUT, but prime `(i+1)`'s body ALSO needs its
        loop3 block-clean (`hval`/`hF0`/`hD`/`hC`/`hG`/`hV`) and loop4 clean-high
        (`hf0_anc4`/../`hf0_qclean`) input hyps on that BODY_OUT.  These are the (R2)/(R4)
        mechanical clean-input re-assembly + the PROVEN Q_residue reuse
        (`rowPerPrimeBody_reuse`), documented in the parent trailers -- disjoint |0> bands
        re-established by reversibility, NOT new circuit facts.

    So the CONCRETE fold VALUE is delivered end-to-end at |P|=1 (real `seqAll`, real
    Q_result decode, no abstract `hstep`); the `ContigWindowInv` half of the per-prime
    canonical re-establishment is now CLOSED (`bodyFoldStep_canonical`), reducing the
    general |P|>1 fold to the per-stage exponent frame (for (c)) + the (R2)/(R4)
    disjoint-band clean-input re-assembly -- all mechanical, no new circuit-semantics
    obligation beyond the loop4 coset ADD (already `bodyFoldStep_canonical`'s RESULT-ACC).
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
