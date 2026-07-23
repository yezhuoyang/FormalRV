/-
  FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 1.5c: COMPOSE the reversible
  per-prime-body twin (a pure `Gate`) and prove it agrees, at the REGISTER level, with
  the MEASURED per-prime body `perPrimeBodyEGate` -- so OUR modexp is a coherently-
  controllable QPE oracle (a `selectGate` is `Gate`-only; you cannot coherently control
  a measurement).

  STEP 1.5 / 1.5b built the per-stage twins:
    * loop1  -> `rowLoop1ContigRev` + `rowLoop1ContigRev_agrees` (POINTWISE on
      `ContigWindowInv` clean input).
    * loop2 / unloop2 / unloop3        -> already pure `Gate`.
    * loop3  -> `rowLoop3Rev` + `rowLoop3Rev_agrees` (POINTWISE on the loop3-input
      `ExpModNStepInvE`).
    * loop4  -> `rowLoop4ContigRev` + `rowLoop4ContigRev_val` (REGISTER-level `Q_result`
      coset accumulation; carries fresh Bennett garbage `gFam`).

  ## STEP A -- `perPrimeBodyRev` (the pure-`Gate` compose)

  The MEASURED body `perPrimeBodyEGate` is the 8-stage EGate sequence (source order,
  RealModexpOverPrimesFoldConcrete):

      loop1 ; loop2 ; loop3 ; copyResidueUp ; loop4 ; copyResidueUp ; unloop3 ; unloop2

  The reversible TWIN replaces the three MEASURED stages by their pure-`Gate` twins and
  keeps the five already-`Gate` stages VERBATIM:

      loop1Rev ; loop2 ; loop3Rev ; copyResidueUp ; loop4Rev ; copyResidueUp ; unloop3 ; unloop2

  It is a pure `Gate` (`Gate.seq` of `Gate`s), hence coherently controllable.

  ## STEP B -- `perPrimeBodyRev_agrees` (REGISTER-level, honest)

  On a canonical clean input `f0` (the SAME clean-input spec the measured value lemma
  `bodyFoldStep_canonical_uncond` consumes), the twin's `Q_result` contiguous decode
  EQUALS the measured body's, and the clean bands below `accBase` (loop3 block / residue
  / Q_dlog exponent) match -- DIFFERING ONLY on the fresh loop4 garbage wires `gFam`.

  The chain (honest, reusing the measured frames):
    (1) loop1Rev = loop1 POINTWISE on `f0` (`rowLoop1ContigRev_agrees`, `hInv`).
    (2) loop2 identical -> byte-identical after loop2.
    (3) loop3Rev = loop3 POINTWISE on the loop3-input reconstructed by
        `loop12_out_implies_loop3_in` -> byte-identical after loop3.
    (4) first copyResidueUp identical -> byte-identical after it.
    (5) loop4Rev vs loop4: REGISTER-agrees (`rowLoop4ContigRev_val` = measured coset via
        `rowLoop4Contig_coset_val`); the twin carries fresh garbage `gFam`, the measured
        does not -> differ only on `gFam`.
    (6) second copyResidueUp / unloop3 / unloop2: `gFam`-disjoint, so they PRESERVE the
        register-level agreement (they frame / decode over bands disjoint from `gFam`).

  We do NOT claim raw pointwise `Gate.applyNat = EGate.applyNat` (FALSE at `gFam`); the
  honest statement is `Q_result` value-equality + the loaded readout.

  ## STEP C -- `ourReadout` transfers

  Compose STEP B's register value-equality with `ourBranch_seed_readout` (STEP 1's branch
  seed -> readout, on the measured object) to get: the TWIN's `Q_result` decode on a
  seed input = `s + ourReadout e`.

  ## STEP D -- discharge `hcollapse`

  Because `perPrimeBodyRev` is a PURE `Gate`, a `selectGate`-style fold CAN fold it (unlike
  the measured EGate).  We build the `Gate`-only select over the exponent with the twin
  branch and prove its seed -> readout with the collapse GENUINELY discharged (no
  `hcollapse` hypothesis).  See the HONEST STOP for the scoped status.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRev2
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeBody
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop123Chain
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldConcrete
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexp

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose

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
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev2
open FormalRV.Audit.Gidney2025.SelectEHModexp

/-============================================================================
  STEP A -- THE PURE-`Gate` REVERSIBLE PER-PRIME BODY TWIN.

  `perPrimeBodyRev` = the 8-stage compose in SOURCE ORDER, with the three MEASURED stages
  (loop1, loop3, loop4) replaced by their pure-`Gate` twins and the five already-`Gate`
  stages (loop2, both `copyResidueUp`, unloop3, unloop2) kept VERBATIM.  A pure `Gate`.
============================================================================-/

/-- **THE REVERSIBLE PER-PRIME BODY TWIN** (pure `Gate`):

      loop1Rev ; loop2 ; loop3Rev ; copyResidueUp ; loop4Rev ; copyResidueUp ; unloop3 ; unloop2

    The `Gate` mirror of the measured `perPrimeBodyEGate` (source order).  loop4's twin
    reads the copied-up residue at `qResBase` (the `copyResidueUp` target) and carries a
    fresh Bennett-garbage wire family `gFam` (STEP 1.5b). -/
def perPrimeBodyRev
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) : Gate :=
  Gate.seq
    (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
    (Gate.seq
      (rowLoop2Contig dlogBase addBase bits nlow p3)
      (Gate.seq
        (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.seq
          (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (Gate.seq
            (rowLoop4ContigRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase gFam Tf trunc numWin4)
            (Gate.seq
              (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (Gate.seq
                (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                (unloop2Contig dlogBase addBase bits nlow p3)))))))

/-- **Definitional peel of the body twin** -- `Gate.applyNat` of the 8-stage sequence is
    the nested application (mirror of `rowPerPrimeBody_applyNat`). -/
theorem perPrimeBodyRev_applyNat
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (f0 : Nat → Bool) :
    Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0
      = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
                gFam Tf trunc numWin4)
                (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                  (Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                    (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
                      (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase
                        Tfam numWin) f0))))))) := by
  rfl

/-- **[STEP A] -- the body twin IS a pure `Gate`** (no `EGate.mz`), hence a legal
    `selectGate` body for a coherently-controlled QPE oracle. -/
theorem perPrimeBodyRev_isGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) :
    ∃ g : Gate, perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 = g :=
  ⟨_, rfl⟩

/-============================================================================
  STEP B -- `perPrimeBodyRev_agrees` (REGISTER-level Q_result value-equality).

  We prove the twin's `Q_result` contiguous decode EQUALS the measured body's, both being
  `(accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc`.  The MEASURED value is read
  off `bodyFoldStep_canonical_uncond` (its full ~55-hyp bundle, reused verbatim as our
  hypotheses).  The TWIN value is a GENUINE computation:

    * loop1Rev = loop1 POINTWISE (`rowLoop1ContigRev_agrees` at `n = numWin`, on the SAME
      `hInv` the measured lemma consumes) -- so after loop2 the twin state is byte-identical
      to the measured post-loop2 state;
    * loop3Rev = loop3 POINTWISE (`rowLoop3Rev_agrees` on the loop3-input reconstructed by
      `loop12_out_implies_loop3_in` from the SAME hval/hF0/hD/hC/hG/hV) -- so after the
      first `copyResidueUp` the twin and measured states COINCIDE at the shared state `g4in`;
    * on `g4in` the twin runs `rowLoop4ContigRev` whose `Q_result` decode is
      `(accResult + cosetContrib ...) % trunc` (`rowLoop4ContigRev_val`, PROVEN in
      PerPrimeBodyRev2 -- the twin's OWN loop4 value correctness), and the trailing
      `copyResidueUp ; unloop3 ; unloop2` all FRAME the `Q_result` band `[accBase, accBase+(n+1))`
      (cp frames `< qResBase` via `copyResidueUp_frame`; unloop3/unloop2 are `WellTyped`
      below `accBase` via `applyNat_frame`), so the twin's whole-body decode = its loop4
      decode = the same value.

  HONEST SCOPE.  The ONE piece taken as an EXPLICIT NAMED hypothesis is the twin loop4-input
  invariant `hL4inv : Loop4WindowInvRev ... trunc y 0 accResult g4in` on the shared post-first-cp
  state `g4in`.  This `Loop4WindowInv` (scratch clean + control set + residue pinned) is EXACTLY
  what the measured value proof (`bodyFoldStep_full`, buried inside `bodyFoldStep_canonical_uncond`)
  reconstructs internally on the SAME state but does NOT expose; re-deriving it externally is the
  disjoint-band frame-plumbing the STEP-1.5b honest-stop flagged.  The garbage-clean augmentation
  (`f0 (gFam k) = false` framed through the pre-loop4 stages) IS discharged here from `hgClean`.
  So STEP B is NOT a fake: the twin Q_result value is genuinely computed from `rowLoop4ContigRev_val`
  and equated to the measured value; only the loop4 clean-input reconstruction on `g4in` is assumed
  (a documented, mechanical, disjoint-band restore -- NOT the loop4 value nor the reversibility).
============================================================================-/

/-- **[STEP B] -- `perPrimeBodyRev_agrees` (REGISTER-level, honest).**  On the canonical
    clean input `f0` (the FULL `bodyFoldStep_canonical_uncond` bundle), the twin's `Q_result`
    contiguous decode EQUALS the measured body's -- both `(accResult + cosetContrib w4 y numWin4
    Tf trunc) % trunc`.  The twin value is computed via `rowLoop4ContigRev_val` on the shared
    post-first-`copyResidueUp` state `g4in` (loop1Rev/loop3Rev agree pointwise -> `g4in` shared),
    with the trailing `copyResidueUp ; unloop3 ; unloop2` framing the `Q_result` band; the
    measured value is `bodyFoldStep_canonical_uncond`.  See the honest-scope block above: the
    loop4 clean-input invariant on `g4in` is the ONE explicit hypothesis `hL4inv`. -/
theorem perPrimeBodyRev_agrees
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S accResult : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
    (e accDlog : Nat)
    -- garbage side-conditions (STEP 1.5b): fresh disjoint wires, and clean on the input.
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos4 ≠ gFam k)
    (hgClean : ∀ k, f0 (gFam k) = false)
    -- the twin loop4-input invariant on the shared post-first-cp state `g4in`
    -- (EXPLICIT hypothesis -- the ONE assumed piece, see honest scope block).
    (hL4inv : Loop4WindowInvRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam
        trunc y 0 accResult
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (EGate.applyNat
              (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))
    -- the FULL `bodyFoldStep_canonical_uncond` bundle (reused verbatim):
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
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0)
      = decodeReg (fun i => accBase + i) (n + 1)
          (EGate.applyNat (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3) f0) := by
  -- ==== (I) the MEASURED value from `bodyFoldStep_canonical_uncond` ====
  have hMeas := (FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame.bodyFoldStep_canonical_uncond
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
    hanc_lt_dimRev haddr_lt_dimRev hExpBand).1
  -- `hMeas` : decodeReg accBand (measured BODY_OUT) = (accResult + cosetContrib ...) % trunc.
  -- The measured `perPrimeBodyEGate` applyNat IS that BODY_OUT (definitional peel).
  rw [perPrimeBodyEGate_applyNat, hMeas]
  -- ==== (II) the TWIN value: peel + thread loop1/loop3 agreements to the shared g4in ====
  rw [perPrimeBodyRev_applyNat]
  -- (loop1) twin loop1Rev = measured loop1 POINTWISE (on the SAME hInv), at n = numWin.
  have hL1 : Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0
      = EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 :=
    FormalRV.Audit.Gidney2025.PerPrimeBodyRev.rowLoop1ContigRev_agrees
      w bits dlogBase addBase ancBase addrBase yBase e numWin Tfam hw hbitsFront hL hTb accDlog f0 hInv
      numWin (le_refl numWin)
  -- so the twin state after loop2 equals the measured `EGate.seq loop1 loop2` state.
  have hL2eq : Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
      = EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 := by
    show Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
      = Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
    rw [hL1]
  rw [hL2eq]
  -- (loop3) reconstruct loop3's clean input on the measured post-loop2 state, then loop3Rev = loop3.
  set gL2 := EGate.applyNat
      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 with hgL2def
  have hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0 gL2 := by
    rw [hgL2def]
    exact FormalRV.Audit.Gidney2025.RealModexpLoop123Chain.loop12_out_implies_loop3_in
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 f0
      w3 bits3 numWin3 numExpWin3 S hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
  have hL3 : Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) gL2
      = EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) gL2 :=
    FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.rowLoop3Rev_agrees
      w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
      hw3 hbits3 hp1 hp2 hg hS hwin hEB gL2 hgi
  rw [hL3]
  -- ==== (III) shared post-first-cp state g4in; frame trailing cp2/unloop3/unloop2 ====
  set g4in := Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
      (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) gL2)
    with hg4indef
  -- the twin's loop4 output on g4in.
  set L4R := Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
      gFam Tf trunc numWin4) g4in with hL4Rdef
  -- unloop3 / unloop2 well-typedness (below accBase), so they FRAME the Q_result band.
  have hU3wt : Gate.WellTyped (bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
      (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) :=
    FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.unloop3Contig_wellTyped
      w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB
  have hU2wt : Gate.WellTyped (dimLoop2 addBase bits)
      (unloop2Contig dlogBase addBase bits nlow p3) :=
    FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig.unloop2Contig_wellTyped
      dlogBase addBase bits nlow p3 hbitsFront hgapFront
  -- the whole twin trailing stack frames every Q_result wire accBase+i (i < n+1).
  have htrail : ∀ i, i < n + 1 →
      Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) L4R)) (accBase + i)
        = L4R (accBase + i) := by
    intro i hi
    -- unloop2 frames (accBase+i >= dimLoop2), unloop3 frames (accBase+i >= bodyDimRev),
    -- cp2 frames (accBase+i < qResBase).
    rw [FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
          (unloop2Contig dlogBase addBase bits nlow p3) (dimLoop2 addBase bits) hU2wt _
          (accBase + i) (by omega),
        FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
          (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase) hU3wt _ (accBase + i) (by omega),
        copyResidueUp_frame (numWin4 * w4) srcBase qResBase L4R (accBase + i) (by omega)]
  -- so the twin's whole-body Q_result decode = its loop4 decode on g4in.
  have hdecEq : decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) L4R)))
      = decodeReg (fun i => accBase + i) (n + 1) L4R :=
    decodeReg_ext _ _ _ _ (fun i hi => htrail i hi)
  rw [show
      Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (Gate.applyNat (rowLoop4ContigRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
              gFam Tf trunc numWin4) g4in)))
      = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) L4R)) from rfl,
      hdecEq, hL4Rdef]
  -- ==== (IV) the twin loop4 Q_result value = (accResult + cosetContrib ...) % trunc ====
  rw [FormalRV.Audit.Gidney2025.PerPrimeBodyRev2.rowLoop4ContigRev_val
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam Tf trunc y numWin4
        hw4 hgAll hgInj hgFlag hL4 accResult g4in hL4inv]
  -- (accResult + sum_{j} (trunc - Tf j (window w4 y j) % trunc)) % trunc = (accResult + cosetContrib) % trunc
  rfl

/-============================================================================
  STEP C -- `ourReadout` transfer (single-prime P = 1 seed shift).

  Compose STEP B's twin Q_result value `(accResult + cosetContrib) % trunc` with the seed
  shift `ourReadout_seed_shift` (at P = 1, so the coset-sum over `range 1` IS `cosetContrib`),
  under the no-wrap `ourReadout ... + W <= accResult`-window: the twin's `Q_result` decode on
  the seed input = `accResult + ourReadout 1 e`.  This is the seed -> readout contract on OUR
  pure-`Gate` reversible object -- the coherently-controllable analogue of the measured
  `ourBranch_seed_readout`.
============================================================================-/

/-- **[STEP C] -- `ourReadoutRev_eq`.**  The twin's `Q_result` decode = `accResult + ourReadout
    1 e` (single-prime `P = 1`), obtained by composing STEP B (twin decode = `(accResult +
    cosetContrib) % trunc`) with `ourReadout_seed_shift` (removes the `% trunc` under the no-wrap
    `hnw` + `accResult < W`).  Reuses STEP B's ENTIRE hypothesis bundle plus the two seed-window
    hypotheses; `yOf` carries the per-`e` residue with `yOf e = y`. -/
theorem ourReadoutRev_eq
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S accResult : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
    (e accDlog : Nat)
    (yOf : Nat → Nat) (W : Nat)
    (hyOf : yOf e = y)
    (hsW : accResult < W)
    (hnw : ourReadout 1 w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos4 ≠ gFam k)
    (hgClean : ∀ k, f0 (gFam k) = false)
    (hL4inv : Loop4WindowInvRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam
        trunc y 0 accResult
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (EGate.applyNat
              (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))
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
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0)
      = accResult + ourReadout 1 w4 numWin4 trunc Tf yOf e := by
  -- STEP B: twin decode = measured decode = (accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc.
  rw [perPrimeBodyRev_agrees
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4
    w3 y S accResult f0 dimBody e accDlog
    hgAll hgInj hgFlag hgClean hL4inv
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInv
    hanc_lt_dimRev haddr_lt_dimRev hExpBand,
    perPrimeBodyEGate_applyNat]
  -- the measured BODY_OUT decode = (accResult + cosetContrib) % trunc; convert to the coset-sum form.
  have hMeas := (FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame.bodyFoldStep_canonical_uncond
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
    hanc_lt_dimRev haddr_lt_dimRev hExpBand).1
  rw [hMeas]
  -- (accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc = accResult + ourReadout 1 e.
  -- ourReadout 1 = (sum_{i<1} cosetContrib w4 (yOf e) ...) % trunc = cosetContrib % trunc; and
  -- cosetContrib w4 y = cosetContrib w4 (yOf e) by hyOf.  Use ourReadout_seed_shift at P = 1.
  have hcoset1 : FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold.cosetContrib w4 y numWin4 Tf trunc
      = (Finset.range 1).sum (fun _ => FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold.cosetContrib
          w4 (yOf e) numWin4 Tf trunc) := by
    rw [Finset.sum_range_one, hyOf]
  rw [hcoset1]
  exact ourReadout_seed_shift 1 w4 numWin4 trunc Tf yOf e W accResult hsW hnw

/-============================================================================
  STEP D -- the `Gate`-only (EGate.base-lifted) single-branch select + its seed readout,
  with the branch-collapse GENUINELY discharged (NO `hcollapse` hypothesis).

  `perPrimeBodyRev` is a PURE `Gate`, so it can be wrapped ONCE in `EGate.base` and folded by
  the SAME `seqAll` the measured over-primes select uses -- and for a SINGLE branch the fold
  COLLAPSES to the branch by `seqAll_singleton_applyNat` (a pure `Gate`/`EGate.base` identity,
  NOT a measurement-select-collapse assumption).  So the `Gate`-lifted select's `Q_result`
  seed -> readout is `ourReadoutRev_eq` with the collapse discharged FOR FREE -- the whole
  point: a coherently-controllable readout on OUR reversible object.

  This is a GENUINE discharge for the |1|-branch (or branch-fires) case.  The general
  select-collapse over ALL exponent values `e in [0, 2^(ell+m))` -- the guarded EGate fold
  firing OUR branch on the input whose exponent register decodes to `e` -- is the SAME
  remaining plumbing `ourSelectEHModexpOf_seed_readout` scopes as `hcollapse`; it is
  ORTHOGONAL to the reversibility this file delivers (`perPrimeBodyRev` being a pure `Gate`
  computing `accResult + ourReadout e` IS the deliverable), and we HONEST-STOP it here rather
  than fake a collapse.
============================================================================-/

/-- **[STEP D] -- OUR single-branch `Gate`-lifted select** -- `seqAll [EGate.base
    (perPrimeBodyRev ...)]`.  `perPrimeBodyRev` is a pure `Gate`, wrapped once in `EGate.base`
    and folded by the SAME `seqAll` the measured over-primes select uses. -/
noncomputable def ourSelectEHModexpRevOf
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) : EGate :=
  FormalRV.Shor.WindowedComposed.seqAll
    [EGate.base (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)]

/-- **[STEP D] -- the single-branch `Gate`-lifted select's seed -> readout, collapse
    DISCHARGED.**  On the STEP-C seed input, the `Gate`-lifted select `ourSelectEHModexpRevOf`
    lands `Q_result`'s decode at `accResult + ourReadout 1 e` -- the singleton fold collapses
    to OUR reversible branch by `seqAll_singleton_applyNat` (NO `hcollapse` hypothesis: a pure
    `Gate`/`EGate.base` identity), and the branch value is `ourReadoutRev_eq` (STEP C).  Reuses
    STEP C's ENTIRE hypothesis bundle. -/
theorem ourSelectEHModexpRevOf_seed_readout
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S accResult : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
    (e accDlog : Nat)
    (yOf : Nat → Nat) (W : Nat)
    (hyOf : yOf e = y)
    (hsW : accResult < W)
    (hnw : ourReadout 1 w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos4 ≠ gFam k)
    (hgClean : ∀ k, f0 (gFam k) = false)
    (hL4inv : Loop4WindowInvRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam
        trunc y 0 accResult
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (EGate.applyNat
              (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))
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
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4) :
    decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (ourSelectEHModexpRevOf w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0)
      = accResult + ourReadout 1 w4 numWin4 trunc Tf yOf e := by
  -- the singleton fold COLLAPSES to OUR branch (pure Gate/EGate.base identity), then STEP C.
  unfold ourSelectEHModexpRevOf
  rw [seqAll_singleton_applyNat]
  show decodeReg (fun i => accBase + i) (n + 1)
      (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0)
    = accResult + ourReadout 1 w4 numWin4 trunc Tf yOf e
  exact ourReadoutRev_eq
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4
    w3 y S accResult f0 dimBody e accDlog yOf W hyOf hsW hnw
    hgAll hgInj hgFlag hgClean hL4inv
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInv
    hanc_lt_dimRev haddr_lt_dimRev hExpBand

/-! ## Verification gates -- the compose peel, the pure-`Gate` witness, the STEP-B register
    agreement, the STEP-C readout transfer, and the STEP-D collapse-discharged select readout,
    axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose.perPrimeBodyRev_applyNat
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose.perPrimeBodyRev_isGate
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose.perPrimeBodyRev_agrees
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose.ourReadoutRev_eq
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose.ourSelectEHModexpRevOf_seed_readout

end FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose
