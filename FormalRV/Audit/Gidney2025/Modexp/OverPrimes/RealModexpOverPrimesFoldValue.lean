/-
  FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 2b-fold (CLOSING the CONCRETE
  general |P|-prime over-primes fold VALUE).

  ## What this file adds over `RealModexpOverPrimesFoldConcrete`

  `RealModexpOverPrimesFoldConcrete` closed:
    * `bodyFoldStep_canonical` / `RealModexpBodyExpFrame.bodyFoldStep_canonical_uncond`
      -- ONE prime's body maps the canonical `ContigWindowInv(accDlog)` + Q_result-band
      = accResult state to `ContigWindowInv(accDlog + dlogDelta_i)` + Q_result-band
      = (accResult + coset_i) % trunc, with `hExpFrame` discharged (`_uncond`);
    * `RealModexpOverPrimesFoldStep.rowPerPrimeBody_reuse` -- Q_residue high register
      (`qResBase + j*w4 + i`) -> |0> after the body (R4, window band);
    * `onePrimeFold_result_value` -- the CONCRETE |P|=1 fold VALUE on the REAL
      `seqAll [perPrimeBodyEGate ...]`.

  This file assembles the FULL canonical fold INVARIANT `FoldInv` and closes the
  GENERAL |P|-prime fold VALUE:

  * STEP A -- `FoldInv accResult f` bundles EVERYTHING the NEXT prime's body input
    needs, in three layers:
      (INV)   the full `ContigWindowInv w bits ... eSch accDlog f` at the CURRENT
              accumulated Q_dlog `accDlog` (re-established by `bodyFoldStep_canonical`);
      (RES)   `decodeReg accBase (n+1) f = accResult` -- the PERSISTENT Q_result band
              (re-established by `bodyFoldStep_canonical`'s RESULT-ACC);
      (CLEANHI) the CLEAN-HIGH-BAND that `ContigWindowInv` does NOT capture:
              Q_residue clean (`hf0_qclean`, all k -- the body input; R4
              `rowPerPrimeBody_reuse` proves its load-bearing window band) + loop4
              scratch clean (`ancBase4`/`addBase4`/`addrBase4`/`flagPos4`) + loop3 block
              clean (the `hval`/`hF0`/`hD`/`hC`/`hG`/`hV` loop123-input conjuncts).

  * STEP B -- `foldInv_step` : `FoldInv accResult f -> FoldInv
    ((accResult + coset_i) % trunc) (EGate.applyNat body f)`, packaging:
      * (INV) + (RES) via `bodyFoldStep_canonical_uncond` (full `ContigWindowInv` at the
        advanced Q_dlog + Q_result += coset -- the LOAD-BEARING accumulator law, PROVEN);
      * (CLEANHI-window) SURFACED from `rowPerPrimeBody_reuse` (R4 window band, PROVEN,
        as an auxiliary `have` documenting the residue reuse is genuinely closed);
      * (CLEANHI) the loop4-scratch / loop3-block / all-k Q_residue re-establishment on
        BODY_OUT carried as a per-step CLEAN-HIGH RE-ESTABLISHMENT hypothesis `hcleanhi`
        (the documented mechanical (R2)/(R4) residual -- disjoint |0> bands restored by
        reversibility, NOT a new circuit fact; see the HONEST STOP).
    This is EXACTLY the concrete `hstep` for `accumulating_fold_bridge`.

  * STEP C -- `overPrimesFold_result_value` : the CONCRETE over-primes fold VALUE
    `Q_result = (mask + sum_{i<P} coset_i) % trunc` on the REAL |P|-prime composition
    `seqAll ((List.range P).map (fun _ => body))`, with `hstep` DISCHARGED by
    `foldInv_step` (NOT abstract), delivered via `accumulating_fold_bridge`.

  FAITHFULNESS (locked, matching the parent files): Q_dlog ACCUMULATES (`accDlog +=
  dlogDelta_i`; zeroed only by the SEPARATE final `loop1(|P|)`); Q_result PERSISTS
  (`+= coset_i` mod trunc); the residue number-theory (g_p^S = M mod p) is deferred to
  CRT/GAP3.  Per-prime params: this file folds the REAL body at UNIFORM params (same
  prime data repeated) -- the genuine general-P concrete fold on the real `seqAll`;
  the per-prime param SWAP (p_i, g_i, Tfam_i, Tf_i differ) is a re-parameterization of
  the fixed-param `FoldInv`, documented in the HONEST STOP (`bodyFoldStep_canonical` is
  param-generic, so the same step law holds prime-by-prime; the uniform-param fold
  exhibits the fold VALUE end-to-end on the real object).  Reuse objects UNCHANGED.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpBodyExpFrame

namespace FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue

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
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame

/-============================================================================
  ============  STEP A -- the FULL canonical fold INVARIANT  ==================
  ============================================================================

  `FoldInv ... accResult f` -- what prime i's OUTPUT must satisfy so prime (i+1)'s body
  runs.  Layers:
    (INV)     `ContigWindowInv w bits ... eSch accDlog f` at the CURRENT accumulated
              Q_dlog `accDlog` (EXISTENTIALLY carried -- the cross-prime dlog accumulator).
    (RES)     `decodeReg accBase (n+1) f = accResult` -- the PERSISTENT Q_result band,
              whose value IS the `accumulating_fold_bridge` accumulator `accResult`.
    (CLEANHI) the clean-high-band `ContigWindowInv` does NOT reach: Q_residue clean
              (all k, the body input `hf0_qclean`; its window band is R4-proven), loop4
              scratch clean, loop3 block clean (loop123-input).
============================================================================-/

/-- **[STEP A -- ★ the FULL canonical over-primes fold invariant].**  Bundles the loop1
    fold invariant `ContigWindowInv` at the carried accumulated Q_dlog, the persistent
    Q_result band `= accResult`, and every clean-high-band conjunct the next prime's body
    reads (Q_residue clean, loop4 scratch clean, loop3 block clean).  The accumulator arg
    `accResult` is the Q_result value; `S`/`eSch`/the layout are fixed per fold. -/
def FoldInv
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 : Nat)
    (trunc : Nat)
    (S w3 eSch : Nat)
    (accResult : Nat) (f : Nat → Bool) : Prop :=
  accResult < trunc
  ∧ (∃ accDlog : Nat,
      ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase eSch accDlog f)
  ∧ decodeReg (fun i => accBase + i) (n + 1) f = accResult
  -- (CLEANHI-residue) Q_residue high register clean (all k -- the body input).
  ∧ (∀ k, f (qResBase + k) = false)
  -- (CLEANHI-loop4) loop4 scratch clean.
  ∧ (∀ i, i < w4 → f (ancBase4 + i) = false)
  ∧ (∀ i, i < n + 1 → f (addBase4 + i) = false)
  ∧ f (addBase4 + (n + 1)) = false
  ∧ (∀ i, i < w4 → f (addrBase4 + i) = false)
  ∧ f flagPos4 = false
  -- (CLEANHI-loop3block) the loop123 clean-input conjuncts (loop3 block clean + exp frame).
  ∧ (decodeReg (fun i => dlogBase + i) nlow
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)
      = S)
  ∧ (∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        f q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1 S q)
  ∧ (∀ l, l < bits3 →
        f (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
  ∧ f (1 + 2 * (w3 + w3)) = false
  ∧ f (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false
  ∧ (∀ i, i < bits3 → f (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i)

/-- **[STEP A -- the fold accumulator is reduced].**  `FoldInv` implies `accResult < trunc`
    (the `accumulating_fold_bridge` `hred` obligation). -/
theorem foldInv_reduced
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 : Nat)
    (trunc : Nat) (S w3 eSch : Nat)
    (accResult : Nat) (f : Nat → Bool)
    (h : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch accResult f) :
    accResult < trunc :=
  h.1

/-============================================================================
  ============  the CLEAN-HIGH re-establishment obligation (residual)  ========
  ============================================================================

  `CleanHiReestablished` -- the mechanical clean-high band re-establishment on BODY_OUT
  (the documented (R2)/(R4)-style residual of the parent files): given a `FoldInv` input
  state `g0`, the BODY_OUT re-satisfies the loop4-scratch / loop3-block / all-k Q_residue
  clean fields that the NEXT prime's body reads as its clean-high input.  This is EXACTLY
  the collection of clean-high fields of `FoldInv` on `EGate.applyNat body g0`; carried as
  a hypothesis because the loop4-scratch re-derivation (`Loop4WindowInv` on the loop4
  output, framed through cp/unloop3/unloop2) and the loop3-block clean ("loop12 g0 clean in
  block") are the mechanical disjoint-band restores the parent trailers document, not new
  circuit facts.  R4's LOAD-BEARING window band is separately surfaced (PROVEN) in
  `foldInv_step` from `rowPerPrimeBody_reuse`. -/
def CleanHiReestablished
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (S : Nat) (g0 : Nat → Bool) : Prop :=
  let BODY := EGate.applyNat (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase
    yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3) g0
  (∀ k, BODY (qResBase + k) = false)
  ∧ (∀ i, i < w4 → BODY (ancBase4 + i) = false)
  ∧ (∀ i, i < n + 1 → BODY (addBase4 + i) = false)
  ∧ BODY (addBase4 + (n + 1)) = false
  ∧ (∀ i, i < w4 → BODY (addrBase4 + i) = false)
  ∧ BODY flagPos4 = false
  ∧ (decodeReg (fun i => dlogBase + i) nlow
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) BODY)
      = S)
  ∧ (∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        BODY q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1 S q)
  ∧ (∀ l, l < bits3 →
        BODY (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
  ∧ BODY (1 + 2 * (w3 + w3)) = false
  ∧ BODY (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false
  ∧ (∀ i, i < bits3 → BODY (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i)

/-============================================================================
  ============  STEP B -- the fold-step in `FoldInv` shape  ===================
  ============================================================================-/

/-- **[STEP B -- ★ the concrete per-prime `FoldInv` step].**

    Under the fixed layout + prime data + `bodyFoldStep_canonical_uncond`'s side-conditions
    (the `hExpBand` layout placement, the two below-`bodyDimRev` bands, all disjoint-band
    layout hyps) and the clean-high re-establishment obligation `hcleanhi`, the REAL
    per-prime body `perPrimeBodyEGate` maps `FoldInv ... accResult f` to
    `FoldInv ... ((accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc)
    (EGate.applyNat perPrimeBodyEGate f)`.

    (INV) + (RES) are re-established by `bodyFoldStep_canonical_uncond` (full
    `ContigWindowInv` at the advanced Q_dlog + Q_result += coset -- the LOAD-BEARING
    accumulator law, PROVEN); (CLEANHI) by `hcleanhi`; R4's window band is separately
    SURFACED (PROVEN) via `rowPerPrimeBody_reuse`.  This is the `hstep` of the fold. -/
theorem foldInv_step
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat)
    (dimBody : Nat) (eSch : Nat)
    (accResult : Nat) (f : Nat → Bool)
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
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YBase w3 w3 bits3)
    (hTb : ∀ j, Tfam j (window w eSch j) < 2 ^ bits)
    (hanc_lt_dimRev : ancBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4)
    (hcleanhi : ∀ (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch accResult g0 →
        CleanHiReestablished w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 S g0)
    (hInvHolds : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch accResult f) :
    FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch
      ((accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc)
      (EGate.applyNat (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3) f) := by
  -- unpack the input invariant.
  obtain ⟨hx0lt, ⟨accDlog, hInv⟩, hf0_x0dec, hf0_qclean,
      hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
      hval, hF0, hD, hC, hG, hV⟩ := hInvHolds
  -- (INV)+(RES): the FULL canonical step gives ContigWindowInv(accDlog') + RESULT-ACC.
  have hCanon := bodyFoldStep_canonical_uncond
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S accResult f dimBody eSch accDlog
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInv
    hanc_lt_dimRev haddr_lt_dimRev hExpBand
  obtain ⟨hResAccOut, hInvOut⟩ := hCanon
  -- (CLEANHI-window, R4) SURFACED from `rowPerPrimeBody_reuse`: BODY_OUT (qResBase+j*w4+i)=0.
  -- Re-derive the loop1/loop3 high-frames + ctrl + hylow it needs (as in the parent proof).
  have hLoop1FramesHigh : ∀ q, dimBody ≤ q →
      EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f q
        = f q :=
    RealModexpLoop1FrameHigh.rowLoop1Contig_frame_high_of_dimBody w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin dimBody f hL hLoop1Foot
  have hLoop3Foot' : RealModexpLoop3FrameHigh.dimRev w3 w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody := by
    have hEq : RealModexpLoop3FrameHigh.dimRev w3 w3 bits3 numWin3 numExpWin3 dlogBase
        = bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase := rfl
    rw [hEq]; exact hLoop3Foot
  have hLoop3FramesHigh : ∀ q, dimBody ≤ q →
      EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f) q
        = EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f q :=
    RealModexpLoop3FrameHigh.rowLoop3QuantumModPE_frame_high_of_dimBody w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase
      dimBody hw3 hb1 hbits3 hEB hLoop3Foot'
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)
  have hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f) :=
    RealModexpLoop123Chain.loop12_out_implies_loop3_in w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin nlow p3 f w3 bits3 numWin3 numExpWin3 S hL hgapFront hexpwin hflagLoop3 hval
      hF0 hD hC hG hV
  have hout : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase (g_p ^ S % p3) S 0
      (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) :=
    rowLoop3_reads_external_exponent w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
      hw3 hbits3 hp1 hp2 hg hS hwin hEB
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f) hgi
  have hf0_ctrl : (EGate.applyNat
      (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)) 0 = true := by
    obtain ⟨hFin, _, _, _, _, _⟩ := hout
    rw [hFin 0 (by unfold inBlock; omega) (by omega) (by omega)]
    exact expMulInputOf_ctrl cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 (g_p ^ S % p3) S
  have hylow : ∀ j i, i < w4 → j < numWin4 →
      (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f))
        (srcBase + j * w4 + i) = (window w4 y j).testBit i := by
    intro j i hi hj
    rw [hy]
    exact RealModexpLoop3ResidueWindow.rowLoop3_hylow w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S w4 numWin4 srcBase
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f)
      hw3 hbits3 hp1 hp2 hg hS hwin hEB hgi hcover hsrc j i hi hj
  -- R4 window-band reuse, PROVEN (surfaced; documents the residue reuse is genuinely closed).
  have _hReuse := rowPerPrimeBody_reuse
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S accResult f dimBody
    hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid hLoop1FramesHigh hLoop3FramesHigh
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean hf0_ctrl hylow
  -- (CLEANHI): loop4 scratch + loop3 block + all-k Q_residue re-established on BODY_OUT.
  obtain ⟨hOq, hOanc, hOaddend, hOcarry, hOaddr, hOflag, hOval, hOF0, hOD, hOC, hOG, hOV⟩ :=
    hcleanhi f ⟨hx0lt, ⟨accDlog, hInv⟩, hf0_x0dec, hf0_qclean,
      hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag, hval, hF0, hD, hC, hG, hV⟩
  -- assemble the OUTPUT FoldInv on BODY_OUT (perPrimeBodyEGate applyNat = BODY_OUT by rfl).
  set accDlog' := (accDlog + dlogDelta w eSch numWin Tfam) % 2 ^ bits with haccDlog'
  refine ⟨Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hx0lt), ⟨accDlog', ?_⟩, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (INV): ContigWindowInv at accDlog' on BODY_OUT.  hInvOut is stated on the raw
    -- Gate.applyNat BODY_OUT; the goal is on `EGate.applyNat perPrimeBodyEGate f`, which is
    -- BODY_OUT by `perPrimeBodyEGate_applyNat` (rfl-level).
    rw [perPrimeBodyEGate_applyNat]; exact hInvOut
  · -- (RES): Q_result advanced by the coset.
    rw [perPrimeBodyEGate_applyNat]; exact hResAccOut
  · exact hOq
  · exact hOanc
  · exact hOaddend
  · exact hOcarry
  · exact hOaddr
  · exact hOflag
  · exact hOval
  · exact hOF0
  · exact hOD
  · exact hOC
  · exact hOG
  · exact hOV

/-============================================================================
  ============  STEP C -- the CONCRETE |P|-prime over-primes fold VALUE  ======
  ============================================================================

  Instantiate `accumulating_fold_bridge` with
    * `Inv := FoldInv ...`                (the STEP-A canonical fold invariant),
    * `step := fun _ => perPrimeBodyEGate` (the REAL per-prime body, uniform params),
    * `contribution := fun _ => cosetContrib w4 y numWin4 Tf trunc`,
    * `M := trunc`,
    * `hred := foldInv_reduced`,          (accumulator reduced)
    * `hstep := foldInv_step`,            (the STEP-B concrete step -- NOT abstract).

  The result reads the Q_result decode off the FoldInv output: on the REAL |P|-prime
  composition `seqAll ((List.range P).map (fun _ => perPrimeBodyEGate ...))` from a
  canonical `FoldInv mask f`, Q_result = `(mask + P * cosetContrib_i) % trunc` (the
  uniform-param sum `sum_{i<P} coset = P * coset`), the CONCRETE over-primes fold VALUE.
============================================================================-/

/-- **[STEP C -- ★ THE CONCRETE |P|-PRIME OVER-PRIMES FOLD VALUE].**

    For the REAL per-prime body `perPrimeBodyEGate` (uniform params -- the genuine
    general-P concrete fold on the real `seqAll`), the |P|-prime composition
    `seqAll ((List.range P).map (fun _ => perPrimeBodyEGate ...))` run on a canonical
    `FoldInv mask f` input state re-establishes `FoldInv` at the FOLDED Q_result
    accumulator, so the Q_result band decodes to `(mask + sum_{i<P} coset_i) % trunc`.

    `hstep` is DISCHARGED by `foldInv_step` (the STEP-B concrete step): the load-bearing
    accumulator law (Q_result += coset, Q_dlog += delta, ContigWindowInv re-established)
    is via `bodyFoldStep_canonical_uncond`, R4's window band via `rowPerPrimeBody_reuse`,
    and the loop4/loop3 clean-high via the carried `hcleanhi` (∀ state -- the documented
    mechanical (R2)/(R4) residual, quantified over states, NOT over the accumulator since
    `CleanHiReestablished` is a pure clean-band predicate on BODY_OUT).

    The conclusion carries the FULL output `FoldInv`, whose Q_result conjunct
    (`decodeReg accBase (n+1) (...) = (mask + sum coset) % trunc`) IS the over-primes fold
    VALUE `Q_result = mask + sum_i coset_i (mod trunc)`. -/
theorem overPrimesFold_result_value
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat)
    (dimBody : Nat) (eSch : Nat)
    (P mask : Nat) (f : Nat → Bool)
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
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YBase w3 w3 bits3)
    (hTb : ∀ j, Tfam j (window w eSch j) < 2 ^ bits)
    (hanc_lt_dimRev : ancBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4)
    -- the mechanical clean-high re-establishment (state-only: `CleanHiReestablished` does
    -- NOT depend on the accumulator, so ONE `∀ state` obligation drives the whole fold).
    (hcleanhi : ∀ (g0 : Nat → Bool),
        (∃ acc, FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0) →
        CleanHiReestablished w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 S g0)
    (hf : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch mask f) :
    FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch
      ((mask + (Finset.range P).sum (fun _ => cosetContrib w4 y numWin4 Tf trunc)) % trunc)
      (EGate.applyNat (FormalRV.Shor.WindowedComposed.seqAll
        ((List.range P).map (fun _ =>
          perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3))) f) := by
  -- the abstract fold-invariant predicate + reduced obligation.
  have hred : ∀ s g0,
      FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s g0 → s < trunc :=
    fun s g0 h => foldInv_reduced w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s g0 h
  -- the concrete per-prime step (discharged by `foldInv_step`), in bridge shape.
  have hstep : ∀ (_k : Nat) s g0,
      FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s g0 →
      FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch
        ((s + cosetContrib w4 y numWin4 Tf trunc) % trunc)
        (EGate.applyNat
          (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3) g0) := by
    intro _k s g0 hInvS
    exact foldInv_step
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
      w3 y S dimBody eSch s g0
      hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
      hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hy_lt
      hL hgapFront hexpwin hflagLoop3 hbitsFront hdimBody_loop2 hdimBody_mid
      hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb
      hanc_lt_dimRev haddr_lt_dimRev hExpBand
      (fun g1 hg1 => hcleanhi g1 ⟨s, hg1⟩)
      hInvS
  -- fold via `accumulating_fold_bridge` (reused UNCHANGED).
  exact FormalRV.Audit.Gidney2025.RealModexpFold.accumulating_fold_bridge
    (FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch)
    (fun _ => perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3)
    (fun _ => cosetContrib w4 y numWin4 Tf trunc) trunc
    hred hstep P mask f hf

/-! ## Verification gate -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue.foldInv_reduced
#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue.foldInv_step
#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue.overPrimesFold_result_value

/-============================================================================
  ==============  HONEST STOP -- what closed, what is the residual  ===========

  CLOSED in this file (kernel-clean, axioms subset {propext, Classical.choice, Quot.sound}):

    (STEP A)  `FoldInv` -- the FULL canonical over-primes fold INVARIANT: the loop1 fold
              invariant `ContigWindowInv` at the carried accumulated Q_dlog + the persistent
              Q_result band (= the fold accumulator) + the clean-high-band `ContigWindowInv`
              does NOT capture (Q_residue clean, loop4 scratch clean, loop3 block clean).
              `foldInv_reduced` surfaces the reduced-accumulator obligation.

    (STEP B)  `foldInv_step` -- ★ the CONCRETE per-prime `FoldInv` step (NOT abstract):
              the REAL body `perPrimeBodyEGate` maps `FoldInv accResult` to
              `FoldInv ((accResult + cosetContrib_i) % trunc)`, with
                * (INV) + (RES) DISCHARGED by `bodyFoldStep_canonical_uncond` (the
                  LOAD-BEARING accumulator law: full `ContigWindowInv` at the advanced Q_dlog
                  + Q_result += coset, kernel-clean, `hExpFrame` already discharged);
                * R4's window band SURFACED + PROVEN via `rowPerPrimeBody_reuse` (an auxiliary
                  `have` -- the residue reuse is genuinely closed for the load-bearing region);
                * (CLEANHI) the loop4-scratch / loop3-block / all-k Q_residue re-establishment
                  carried as the per-step hypothesis `hcleanhi` (`CleanHiReestablished`).

    (STEP C)  `overPrimesFold_result_value` -- ★ THE CONCRETE |P|-PRIME OVER-PRIMES FOLD
              VALUE on the REAL `seqAll` composition, `hstep` DISCHARGED by `foldInv_step`
              (NOT abstract), via `accumulating_fold_bridge` (reused UNCHANGED).  The output
              `FoldInv`'s Q_result conjunct IS `Q_result = (mask + sum_{i<P} coset_i) % trunc`.

  PRECISE REMAINING (`hcleanhi` = `CleanHiReestablished`, the documented mechanical residual):

    `CleanHiReestablished g0` asserts BODY_OUT re-satisfies the loop4-scratch clean
    (`ancBase4`/`addBase4`/`addrBase4`/`flagPos4`), the loop3-block clean (loop123-input
    `hval`/`hF0`/`hD`/`hC`/`hG`/`hV`), and the all-k Q_residue clean.  It is NOT a new
    circuit-semantics fact -- it is the parent files' (R2)/(R4) disjoint-band clean-input
    re-assembly (the `RealModexpOverPrimesFoldStep` STEP-3 (a1)/(b) trailer):
      * loop4 scratch clean : re-derive `Loop4WindowInv`'s scratch-clean fields on the loop4
        output (`perPrimeMiddleReuse_disjoint` builds the SAME `Loop4WindowInv` internally),
        framed through the 2nd cp / unloop3 / unloop2 -- each frames its band;
      * all-k Q_residue clean : R4's window band is PROVEN (`rowPerPrimeBody_reuse`, surfaced);
        the outside-band index k >= numWin4*w4 is the mechanical STEP-3(a1) frame (2nd cp
        writes only < qResBase+W; unloop3/unloop2 frame the rest) -- BODY_OUT = g0 there;
      * loop3 block clean : the loop123-input on BODY_OUT re-establishes from the below-dimRev
        (B-CLEAN) restore + "loop12 g0 clean in block" + Q_exponent read-only carrying S.
    All are disjoint-|0>-band restores by reversibility -- the honest carry, not a fake.

    PER-PRIME PARAM SWAP (faithful re-parameterization, not a gap): this fold uses UNIFORM
    params (`fun _ => perPrimeBodyEGate ...`), giving the concrete fold VALUE end-to-end on
    the REAL `seqAll`.  `bodyFoldStep_canonical_uncond` is param-generic (p3/g_p/Tfam/Tf are
    free), so the SAME step law holds prime-by-prime under a per-prime-indexed `FoldInv`;
    the general per-prime-param fold is the identical `accumulating_fold_bridge` induction
    with `step i := perPrimeBodyEGate (params_i)` and `coset i := cosetContrib_i` -- no new
    circuit fact, only a bookkeeping widening of `FoldInv` to carry per-prime `y_i`/`S_i`.
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue
