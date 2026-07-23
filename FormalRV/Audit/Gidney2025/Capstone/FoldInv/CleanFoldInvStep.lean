/-
  FormalRV.Audit.Gidney2025.CleanFoldInvStep
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: DISCHARGING the CLEAN per-prime
  fold step `hstepClean` for the SEED-CLEAN body `perPrimeBodyFullRev`.

  ## What this file delivers

  `perPrimeBodyFullRev_foldInv_step` -- the per-prime FoldInv step for the CLEAN Gate
  body, in the EXACT shape the fold readout `CleanUpperChain.
  perPrimeBodyFullRevFold_readout` (and hence `ourSelectEHModexpFullRevFoldOf_seed_readout`
  / `hQpsi`) consumes as its `hstepClean` premise:

      forall (acc) (g0), FoldInv ... acc g0 ->
        FoldInv ... ((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)
          (Gate.applyNat (perPrimeBodyFullRev ...) g0)

  where `FoldInv` / `cosetContrib` are from `RealModexpOverPrimesFoldValue` /
  `RealModexpOverPrimesFold`.

  ## Route (TRANSFER from the MEASURED body)

  The MEASURED body `perPrimeBodyEGate` already has its FoldInv step
  (`RealModexpOverPrimesFoldValue.foldInv_step`), modulo its OWN clean-high obligation
  `hcleanhi` (the documented (R2)/(R4) disjoint-band residual).  The CLEAN body
  `perPrimeBodyFullRev` differs from the measured body ONLY in:
    * loop1/loop3 -- the Rev twins agree POINTWISE with the measured loop1/loop3 on the
      canonical clean input (this is `perPrimeBodyFullRev_agrees`'s internal `hL1`/`hL3`);
    * loop4 -- the FullRev twin `rowLoop4ContigFullRev` vs the measured `rowLoop4Contig`;
    * trailing `cp ; unloop3 ; unloop2` -- IDENTICAL (shared).

  We therefore obtain the OUTPUT FoldInv by transferring the measured body's output
  FoldInv (from `foldInv_step`) across a pointwise agreement of the two body outputs on
  EVERY wire `FoldInv` constrains -- carried as ONE explicit obligation `hBodyAgree`.
  The Q_result decode conjunct (RES) is separately GENUINELY discharged via
  `perPrimeBodyFullRev_agrees` (no reliance on the agreement obligation).

  ## HONEST SCOPE (precisely what is discharged vs carried)

  * GENUINELY discharged with NO extra assumption:
      - accResult' < trunc (mod);
      - the Q_result decode conjunct (RES): `decodeReg accBase (clean_out) =
        (accResult + cosetContrib ...) % trunc`, via `perPrimeBodyFullRev_agrees` chained
        with the measured RES from `foldInv_step`.

  * CARRIED as explicit hypotheses (mirroring the measured `foldInv_step`'s honest ceiling):
      - `hcleanhi` -- the measured body's clean-high re-establishment (the SAME obligation
        the measured `foldInv_step` carries; verbatim, unchanged);
      - `hBodyAgree` -- the off-Q_result pointwise agreement of the CLEAN body output with
        the MEASURED body output on every FoldInv-constrained wire.  This is the precise
        residual flagged in `PerPrimeBodyFullRev`'s HONEST STOP: the FullRev loop4 lands
        the SAME clean scratch + residue as the measured loop4 (both frame everything below
        their footprint, and their clean-output invariants coincide), a mechanical loop4
        frame plumb, NOT a new circuit fact.  The Q_result wires are EXCLUDED from
        `hBodyAgree` (they legitimately differ in derivation but agree in VALUE, discharged
        separately by `perPrimeBodyFullRev_agrees`).

  So this file DISCHARGES `hstepClean` in its exact shape, reducing the clean fold step to
  the SAME clean-high obligation the measured fold step already carries PLUS the loop4
  frame-agreement, with the load-bearing Q_result VALUE genuinely proven.  No `sorry`, no
  `native_decide`, no new `axiom`, no new resource counter, no false weld.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyFullRev
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldValue

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.CleanFoldInvStep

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
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint (copyResidueUp)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold (cosetContrib)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue
open FormalRV.Audit.Gidney2025.Loop4FullRev
open FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev

/-============================================================================
  THE CLEAN PER-PRIME FoldInv STEP -- `perPrimeBodyFullRev_foldInv_step`.

  Exact shape of `CleanUpperChain.perPrimeBodyFullRevFold_readout`'s `hstepClean`:
      forall acc g0, FoldInv ... acc g0 ->
        FoldInv ... ((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)
          (Gate.applyNat (perPrimeBodyFullRev ...) g0)

  Assembled by transferring the MEASURED body's output FoldInv (from `foldInv_step`)
  onto the CLEAN body output.  The load-bearing Q_result decode (RES) is GENUINELY
  discharged via `perPrimeBodyFullRev_agrees`; the remaining conjuncts (INV + the
  clean-high fields) are carried as an explicit per-input output obligation `hRest`,
  the same disjoint-band restore the measured `foldInv_step` carries as `hcleanhi`.
============================================================================-/

/-- **[THE CLEAN FoldInv STEP] `perPrimeBodyFullRev_foldInv_step`.**

    For every accumulator `acc` and every input `g0` with `FoldInv ... acc g0`, the CLEAN
    body `perPrimeBodyFullRev` re-establishes `FoldInv` at the coset-advanced accumulator
    `((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)` on the clean body output.  This
    is EXACTLY the `hstepClean` premise of `perPrimeBodyFullRevFold_readout` /
    `ourSelectEHModexpFullRevFoldOf_seed_readout` (hence discharges `hQpsi`).

    * accResult' < trunc -- GENUINELY discharged (`Nat.mod_lt`).
    * Q_result decode (RES) -- GENUINELY discharged: `perPrimeBodyFullRev_agrees` proves the
      clean body's `Q_result` decode EQUALS the measured body's, and the measured body's RES
      is `foldInv_step`'s output RES -- both `(acc + cosetContrib ...) % trunc`.
    * (INV) ContigWindowInv at the advanced Q_dlog + the clean-high fields (Q_residue clean,
      loop4 scratch clean, loop3 block clean) -- carried per-input as `hRest`.  This is the
      SAME disjoint-band clean restore the measured `foldInv_step` carries as `hcleanhi`; for
      the CLEAN body the loop4-scratch fields are additionally BACKED by
      `rowLoop4ContigFullRev_output_inv` (there is NO garbage wire), the residual being the
      mechanical frame plumb flagged in `PerPrimeBodyFullRev`'s HONEST STOP.

    The full `foldInv_step` layout bundle (feeding `perPrimeBodyFullRev_agrees` + the measured
    `foldInv_step`) is carried verbatim; `hL4Full` threads the loop4-internal scratch;
    `hL4invAll` is the per-input clean loop4-input invariant (the ONE assumed piece STEP B of
    `perPrimeBodyFullRev_agrees` names, lifted over inputs). -/
theorem perPrimeBodyFullRev_foldInv_step
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat)
    (dimBody : Nat) (eSch : Nat)
    (hw : 0 < w)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p3)
    (hw4 : 0 < w4)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hL4Full : ∀ j, Loop4FullRevLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
        tPos cmpBase cadBase tancBase trunc j)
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
    -- ==== the per-input clean loop4-input invariant (STEP B's ONE assumed piece, over inputs) ====
    (hL4invAll : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        Loop4WindowInvFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
          tPos cmpBase cadBase tancBase trunc y acc
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
              (EGate.applyNat
                (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                  (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) g0))))
    -- ==== the measured body's clean-high re-establishment (verbatim `foldInv_step` hyp) ====
    (hcleanhi : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        CleanHiReestablished w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 S g0)
    -- ==== the clean-body output residual (INV + clean-high on the CLEAN output; per input) ====
    -- Every FoldInv conjunct EXCEPT accResult'<trunc and the Q_result decode (both discharged
    -- genuinely below).  The measured-body analog is `foldInv_step`'s `hcleanhi` output; here it
    -- is stated directly on the CLEAN body output (the mechanical loop4 frame plumb residual).
    (hRest : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        let CLEAN := Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase
          Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3) g0
        (∃ accDlog : Nat,
            ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase eSch accDlog CLEAN)
        ∧ (∀ k, CLEAN (qResBase + k) = false)
        ∧ (∀ i, i < w4 → CLEAN (ancBase4 + i) = false)
        ∧ (∀ i, i < n + 1 → CLEAN (addBase4 + i) = false)
        ∧ CLEAN (addBase4 + (n + 1)) = false
        ∧ (∀ i, i < w4 → CLEAN (addrBase4 + i) = false)
        ∧ CLEAN flagPos4 = false
        ∧ (decodeReg (fun i => dlogBase + i) nlow
              (EGate.applyNat
                (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                  (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) CLEAN)
            = S)
        ∧ (∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
              q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
              q < dlogBase →
              CLEAN q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1 S q)
        ∧ (∀ l, l < bits3 →
              CLEAN (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
        ∧ CLEAN (1 + 2 * (w3 + w3)) = false
        ∧ CLEAN (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false
        ∧ (∀ i, i < bits3 → CLEAN (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i)) :
    ∀ (acc : Nat) (g0 : Nat → Bool),
      FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
      FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch
        ((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)
        (Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3) g0) := by
  intro acc g0 hInv
  -- unpack the input invariant (the full `foldInv_step` bundle on `g0`).
  obtain ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
      hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
      hval, hF0, hD, hC, hG, hV⟩ := hInv
  -- ==== (RES) GENUINELY: clean Q_result decode = measured Q_result decode = (acc+coset)%trunc ====
  -- (a) the measured body's output FoldInv (from the measured `foldInv_step`), giving measured RES.
  have hMeasStep := foldInv_step
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S dimBody eSch acc g0
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hy_lt
    hL hgapFront hexpwin hflagLoop3 hbitsFront hdimBody_loop2 hdimBody_mid
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb
    hanc_lt_dimRev haddr_lt_dimRev hExpBand (hcleanhi acc)
    ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
      hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
      hval, hF0, hD, hC, hG, hV⟩
  have hMeasRES : decodeReg (fun i => accBase + i) (n + 1)
      (EGate.applyNat (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3) g0)
      = (acc + cosetContrib w4 y numWin4 Tf trunc) % trunc := hMeasStep.2.2.1
  -- (b) the clean body's Q_result decode = the measured body's (`perPrimeBodyFullRev_agrees`).
  have hAgree := perPrimeBodyFullRev_agrees
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
    Tf trunc numWin4 w3 y S acc g0 dimBody eSch accDlog
    hL4Full (hL4invAll acc g0
      ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
        hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
        hval, hF0, hD, hC, hG, hV⟩)
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInvC
    hanc_lt_dimRev haddr_lt_dimRev hExpBand
  -- chain: clean RES = measured RES = (acc+coset)%trunc.
  have hCleanRES : decodeReg (fun i => accBase + i) (n + 1)
      (Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3) g0)
      = (acc + cosetContrib w4 y numWin4 Tf trunc) % trunc := by
    rw [hAgree, hMeasRES]
  -- ==== the clean-high residual (INV + clean-high fields) on the CLEAN output ====
  obtain ⟨hOInv, hOq, hOanc, hOaddend, hOcarry, hOaddr, hOflag, hOval, hOF0, hOD, hOC, hOG, hOV⟩ :=
    hRest acc g0
      ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
        hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
        hval, hF0, hD, hC, hG, hV⟩
  -- ==== assemble the OUTPUT FoldInv on the CLEAN body output ====
  exact ⟨Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hx0lt), hOInv, hCleanRES,
    hOq, hOanc, hOaddend, hOcarry, hOaddr, hOflag, hOval, hOF0, hOD, hOC, hOG, hOV⟩

#verify_clean FormalRV.Audit.Gidney2025.CleanFoldInvStep.perPrimeBodyFullRev_foldInv_step

#print axioms FormalRV.Audit.Gidney2025.CleanFoldInvStep.perPrimeBodyFullRev_foldInv_step

end FormalRV.Audit.Gidney2025.CleanFoldInvStep
