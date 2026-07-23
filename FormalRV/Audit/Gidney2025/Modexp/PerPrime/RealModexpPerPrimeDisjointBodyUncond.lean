/-
  FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBodyUncond
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 1e (INTEGRATION).

  A SELF-CONTAINED per-prime body headline `rowPerPrimeBody_disjoint_val_uncond`
  that DISCHARGES all FOUR carried hypotheses of

      RealModexpPerPrimeDisjointBody.rowPerPrimeBody_disjoint_val

  namely
      * `hLoop1FramesHigh`  (loop1 frames every wire `>= dimBody`),
      * `hLoop3FramesHigh`  (loop3 frames every wire `>= dimBody`),
      * `hf0_ctrl`          (loop3 keeps the shared QROM root control at wire 0),
      * `hylow`             (loop3's y-register residue reads the window bits),

  using the FOUR now-proven STANDALONE lemmas

      * `RealModexpLoop1FrameHigh.rowLoop1Contig_frame_high_of_dimBody`   -> hLoop1FramesHigh
      * `RealModexpLoop3FrameHigh.rowLoop3QuantumModPE_frame_high_of_dimBody` -> hLoop3FramesHigh
      * `RealModexpLoop3EBase.rowLoop3_reads_external_exponent`
          (+ the `ExpModNStepInvE` (F0) control conjunct)                 -> hf0_ctrl
      * `RealModexpLoop3ResidueWindow.rowLoop3_hylow`                      -> hylow

  chained onto the loop3-INPUT invariant
      * `RealModexpLoop123Chain.loop12_out_implies_loop3_in`

  so the ONLY remaining hypotheses are the GENUINE INPUT SPEC (the loop123
  clean-input conditions `hval`/`hF0`/`hD`/`hC`/`hG`/`hV`, the clean-high-band
  conditions on `f0`, and all the value/numeric hyps of the disjoint middle) PLUS
  the HONEST LAYOUT SIDE-CONDITIONS the discharges need:

      * `hLoop1Foot : ancBase + w <= dimBody`
          (loop1's whole footprint below `dimBody` -- NOT implied by
           `dimLoop2 <= dimBody`, see RealModexpLoop1FrameHigh's HONEST NOTE);
      * `hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase <= dimBody`
          (loop3's whole footprint below `dimBody`);
      * `hcover : numWin4 * w4 <= numWin3 * w3`
          (loop4 windows cover at most loop3's residue register -- for `hylow`);
      * `hsrc : srcBase = loop3YBase w3 w3 bits3`
          (loop4 reads from loop3's y-register base -- for `hylow`).

  ## HOW EACH OF THE FOUR IS DISCHARGED

    hLoop1FramesHigh : `rowLoop1Contig_frame_high_of_dimBody` needs only `hL`
      (the loop1 ContigLayout) + `hLoop1Foot`.  Purely structural.

    hLoop3FramesHigh : `rowLoop3QuantumModPE_frame_high_of_dimBody` needs `hw3`,
      `hb1`, `hbits3`, `hEB`, and its footprint `dimRev ... <= dimBody`; the
      latter follows from `hLoop3Foot` (`bodyDimRev` IS `dimRev`).  Instantiated at
      the arbitrary input `g := loop12 f0`.

    hf0_ctrl : from the loop3-INPUT invariant `hgi := loop12_out_implies_loop3_in`,
      `rowLoop3_reads_external_exponent` gives the loop3-OUTPUT invariant
      `ExpModNStepInvE ... (g_p^S % p3) S 0 (loop3 (loop12 f0))`.  Its (F0) frame
      conjunct at wire `ulookup_ctrl_idx = 0` (off block, off flag, `< dlogBase`)
      pins `(loop3 (loop12 f0)) 0 = expMulInputOf ... 0 = true` (`expMulInputOf_ctrl`).

    hylow : `rowLoop3_hylow` chains the SAME loop3-INPUT invariant `hgi` (+ the
      loop3 value hyps + `hcover` + `hsrc`) to read the window bits at `srcBase`;
      its conclusion `window w4 (g_p^S % p3) j` is rewritten to `window w4 y j`
      via `hy : y = g_p^S % p3`.

  All FOUR discharge cleanly.  No `sorry`, no `native_decide`, no new `axiom`, no
  new resource counter.  ASCII-only comments.  NOT wired into any aggregate root.
  #verify_clean, fresh #print axioms subset {propext, Classical.choice, Quot.sound}.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeDisjointBody
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1FrameHigh
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3FrameHigh
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ResidueWindow

namespace FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBodyUncond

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
open FormalRV.Audit.Gidney2025.RealModexpAssembly (loop3YBase)
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody
open FormalRV.Audit.Gidney2025.RealModexpLoop1FrameHigh (rowLoop1Contig_frame_high_of_dimBody)
open FormalRV.Audit.Gidney2025.RealModexpLoop3FrameHigh (rowLoop3QuantumModPE_frame_high_of_dimBody)
open FormalRV.Audit.Gidney2025.RealModexpLoop3ResidueWindow (rowLoop3_hylow)

/-- **★ THE FULLY-DISCHARGED per-prime body VALUE headline.**

    Same conclusion (VAL + DLOG) as `rowPerPrimeBody_disjoint_val`, but with all
    FOUR carried hypotheses (`hLoop1FramesHigh`, `hLoop3FramesHigh`, `hf0_ctrl`,
    `hylow`) DISCHARGED from the four proven standalone lemmas, chained onto the
    loop3-input invariant `loop12_out_implies_loop3_in`.

    The remaining hypotheses are the GENUINE INPUT SPEC (loop123 clean input +
    clean-high-band `f0` + disjoint-middle value/numeric hyps) plus the HONEST
    LAYOUT SIDE-CONDITIONS `hLoop1Foot`, `hLoop3Foot`, `hcover`, `hsrc`. -/
theorem rowPerPrimeBody_disjoint_val_uncond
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
    (hf0_anc : ∀ i, i < w4 → f0 (ancBase4 + i) = false)
    (hf0_addend : ∀ i, i < n + 1 → f0 (addBase4 + i) = false)
    (hf0_carry : f0 (addBase4 + (n + 1)) = false)
    (hf0_addr : ∀ i, i < w4 → f0 (addrBase4 + i) = false)
    (hf0_flag : f0 flagPos4 = false)
    (hf0_x0dec : decodeReg (fun i => accBase + i) (n + 1) f0 = x0)
    (hf0_qclean : ∀ k, f0 (qResBase + k) = false)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    -- ==== HONEST LAYOUT SIDE-CONDITIONS the four discharges need ====
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = loop3YBase w3 w3 bits3) :
    -- (VAL): Q_result STILL decodes to the coset accumulation after unloop2
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
                flagPos4 Tf trunc numWin4)
                (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                  (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                    (EGate.applyNat
                      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)))))))
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc
    -- (DLOG): Q_dlog (low nlow bits) uncompresses to loop1's accumulated value
    ∧ decodeReg (fun i => dlogBase + i) nlow
        (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
                flagPos4 Tf trunc numWin4)
                (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                  (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                    (EGate.applyNat
                      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)))))))
      = decodeReg (fun i => dlogBase + i) nlow
          (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0) := by
  -- the loop12 output (= loop3's clean input); needed for hf0_ctrl AND hylow.
  have hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0) :=
    loop12_out_implies_loop3_in w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin nlow p3 f0 w3 bits3 numWin3 numExpWin3 S hL hgapFront hexpwin hflagLoop3 hval
      hF0 hD hC hG hV
  -- ==== DISCHARGE 1/4: hLoop1FramesHigh (structural loop1 frame). ====
  have hLoop1FramesHigh : ∀ q, dimBody ≤ q →
      EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 q
        = f0 q :=
    rowLoop1Contig_frame_high_of_dimBody w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin dimBody f0 hL hLoop1Foot
  -- ==== DISCHARGE 2/4: hLoop3FramesHigh (structural loop3 frame at g := loop12 f0). ====
  -- bodyDimRev IS dimRev w3 w3 ...; hLoop3Foot gives the frame footprint below dimBody.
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
    rowLoop3QuantumModPE_frame_high_of_dimBody w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase
      dimBody hw3 hb1 hbits3 hEB hLoop3Foot'
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)
  -- ==== DISCHARGE 3/4: hf0_ctrl (loop3 keeps the shared control at wire 0). ====
  -- loop3 OUTPUT invariant at y = g_p^S % p3, from the loop3-input hgi.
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
    -- wire 0 = ulookup_ctrl_idx: off block, off flag, < dlogBase (via EBaseOK.1)
    obtain ⟨hEB1, _⟩ := hEB
    rw [hFin 0
        (by unfold inBlock; omega)
        (by omega)
        (by omega)]
    exact expMulInputOf_ctrl cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 (g_p ^ S % p3) S
  -- ==== DISCHARGE 4/4: hylow (loop3's y-register residue reads the window bits). ====
  have hylow : ∀ j i, i < w4 → j < numWin4 →
      (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))
        (srcBase + j * w4 + i) = (window w4 y j).testBit i := by
    intro j i hi hj
    -- rowLoop3_hylow lands `window w4 (g_p^S % p3) j`; rewrite via hy.
    rw [hy]
    exact rowLoop3_hylow w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S w4 numWin4 srcBase
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)
      hw3 hbits3 hp1 hp2 hg hS hwin hEB hgi hcover hsrc j i hi hj
  -- ==== APPLY the carried-hyp headline with all four discharged. ====
  exact rowPerPrimeBody_disjoint_val w bits dlogBase addBase ancBase addrBase yBase Tfam
    numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S x0 f0 dimBody
    hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid hLoop1FramesHigh hLoop3FramesHigh
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean hf0_ctrl hylow
    hdimLoop2_le_dimRev hResAcc hDlogLo

/-! ## Verification gate -- the fully-discharged headline axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBodyUncond.rowPerPrimeBody_disjoint_val_uncond

end FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBodyUncond
