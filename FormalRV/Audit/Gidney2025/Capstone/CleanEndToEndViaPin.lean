/-
  FormalRV.Audit.Gidney2025.CleanEndToEndViaPin
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: make the reconciled CLEAN-oracle
  headline GENUINELY CONSUME the UNCONDITIONAL overlap pin.

  The reconciled end-to-end
  `CleanHovReconcile.ourEH_end_to_end_clean_reconciled` takes the overlap
  DEFICIT `hdef` as a BARE hypothesis.  This file DISCHARGES `hdef` from the
  UNCONDITIONAL pin by COMPOSING two EXISTING theorems:

    * the UNCONDITIONAL pin builder
        `CleanUpperChain.our_realFullOverlap_pin_holds_clean`
      (produces `RealFullOverlap.RealFullOverlapPin ...` with NO seed-swap
      hypothesis -- its last premise `OurPsiSeedSwapOffQBand` is DISCHARGED
      internally by `CleanUpperChain.ourCleanP_psiSeedSwap_offQBand`, the CLEAN
      body's genuine seed-independence THEOREM), and

    * the deficit-of-pin
        `RealFullOverlap.ourRealOverlap_hov_deficit_of_pin`
      (consumes the pin + the paper's deviation bounds and produces exactly the
      deficit shape `1 - Re(overlap)/(2^nx*2^ny) <= eps/S`).

  The pin's LHS overlap is bridged to `CleanHovReconcile.ourRealFullOverlap`
  (the reconciled headline's `bigOverlap`) via the `rfl` lemma
  `CleanHovReconcile.ourRealFullOverlap_eq_pin_lhs`.

  ## What this file delivers

    (1) `ourClean_hdef_from_pin` -- PROVES the deficit shape
          `1 - (ourRealFullOverlap ...).re / ((2:Real)^nx*(2:Real)^ny) <= eps/S`
        by BUILDING the pin (`our_realFullOverlap_pin_holds_clean`, with `hswap`
        DISCHARGED via `ourCleanP_psiSeedSwap_offQBand`) and CONSUMING it
        (`ourRealOverlap_hov_deficit_of_pin`).  The `psiOut` is the LITERAL CLEAN
        oracle output `fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf
        ...) (seedIn (x + 2^nx*y) s)`.

    (2) `ourEH_end_to_end_clean_via_pin` -- the HEADLINE with `hdef` DISCHARGED by
        (1) (a `have`, NOT a hypothesis), forwarding everything else to
        `ourEH_end_to_end_clean_reconciled`.  So the end-to-end now GENUINELY
        CONSUMES the UNCONDITIONAL pin: the deviation bounds (Assumption 2), the
        Q_result read-off `hQpsi`, the exponent extractor `hExpAgree`, and the
        seedIn-structure inputs for `ourCleanP_psiSeedSwap_offQBand` are the
        residual hypotheses -- and the pin's seed-swap `hswap` is DISCHARGED (no
        longer a bare assumption).  CONCLUSION unchanged: on OUR
        `ourWeldedTauSuccessMass (ourWeldedUniformState_clean ...)` at
        `ourReadout`, general `w4`/`P`, plus factoring.

  ## HONEST SCOPE

  `hQpsi` (the bit-level Q_result read-off) is CARRIED as an input.  It is the
  honest readout obligation, dischargeable in principle from the clean oracle's
  `ourSelectEHModexpFullRevFoldOf_seed_readout` (decode value `s + ourReadout`)
  plus a decode->testBit bridge (`decodeReg_testBit`) -- but doing so soundly
  requires bridging the `ourBAct` exponent-index convention (`x + d*y`) against the
  branch encoding (`x + 2^nx*y`) and threading the seedIn->FoldInv actual-circuit
  bundle, which is the same ~80-hypothesis crux flagged throughout the thread.  So
  we CARRY it, not fake it.  What IS delivered (the KEY): the pin is BUILT (via
  `our_realFullOverlap_pin_holds_clean`) and CONSUMED (via
  `ourRealOverlap_hov_deficit_of_pin`) inside the headline, with `hswap` GENUINELY
  DISCHARGED by `ourCleanP_psiSeedSwap_offQBand`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false
  weld, no `ourReadout = truncCleanReadout`.  ASCII-only comments.  General `w4`,
  general `P`.  NOT wired into any aggregate root; does NOT edit any existing
  theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.CleanUpperChain
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanHovReconcile

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.CleanEndToEndViaPin

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS
open FormalRV.CFS (ehUniformAmp)
open FormalRV.Audit.Gidney2025.CleanUpperChain (ourSelectEHModexpFullRevFoldOf
  perPrimeBodyFullRevFold ourCleanP_psiSeedSwap_offQBand our_realFullOverlap_pin_holds_clean)
open FormalRV.Audit.Gidney2025.RealFullOverlap (ourBIdeal ourBAct
  ourRealOverlap_hov_deficit_of_pin)
open FormalRV.Audit.Gidney2025.CleanHovReconcile (ourRealFullOverlap
  ourRealFullOverlap_eq_pin_lhs ourEH_end_to_end_clean_reconciled ourPhiUnitFn)
open FormalRV.Audit.Gidney2025.CleanPeriodFinding (ourWeldedUniformState_clean)
open scoped BigOperators ComplexConjugate

/-============================================================================
  (1) -- DISCHARGE the deficit `hdef` from the UNCONDITIONAL pin.

  BUILD the pin via `our_realFullOverlap_pin_holds_clean` (its last premise
  `OurPsiSeedSwapOffQBand` DISCHARGED internally by `ourCleanP_psiSeedSwap_offQBand`,
  the CLEAN body's genuine seed-independence THEOREM), then CONSUME it via
  `ourRealOverlap_hov_deficit_of_pin`, and bridge the pin's LHS overlap to
  `ourRealFullOverlap` (the reconciled headline's `bigOverlap`) via
  `ourRealFullOverlap_eq_pin_lhs`.
============================================================================-/

/-- **[(1) -- the deficit DISCHARGED from the pin].**  For the LITERAL CLEAN oracle
    output `psiOut x y s = Gate.applyNat (ourSelectEHModexpFullRevFoldOf ...)
    (seedIn (x + 2^nx*y) s)`, the reconciled headline's deficit
      `1 - (ourRealFullOverlap ...).re / ((2:Real)^nx*(2:Real)^ny) <= eps/S`
    holds.

    PROOF ARCHITECTURE (compose, do not rebuild):
      * `hswap := ourCleanP_psiSeedSwap_offQBand ...` -- the CLEAN oracle's genuine
        seed-swap-off-band THEOREM (STEP C of `CleanUpperChain`); DISCHARGES the
        pin's last premise `OurPsiSeedSwapOffQBand` WITHOUT any garbage assumption.
      * `hpin := our_realFullOverlap_pin_holds_clean ... hswap ...` -- the
        UNCONDITIONAL pin `RealFullOverlapPin`, BUILT (no seed-swap hypothesis).
      * `ourRealOverlap_hov_deficit_of_pin ... hpin` -- CONSUMES the pin + the
        deviation bounds -> the deficit on the raw double-superposition overlap.
      * `ourRealFullOverlap_eq_pin_lhs` (a `rfl`) -- rewrites `ourRealFullOverlap`
        (the reconciled headline's `bigOverlap`) into the pin-deficit's raw-sum LHS.

    `hQpsi` (bit-level Q_result read-off) and `hExpAgree` (exponent extractor) are
    CARRIED -- the honest readout / injectivity obligations (see header).  General
    `w4`, general `P`. -/
theorem ourClean_hdef_from_pin
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (Pcount : Nat)
    (seedIn : Nat → Nat → (Nat → Bool))
    (accResult : Nat) (yOf : Nat → Nat)
    (g h N d t nx ny W S eps : Nat) (hW : 0 < W)
    (hNq : 0 < N / 2 ^ t) (hS : 0 < S)
    (hband : accBase4 + (nn + 1) ≤ dim)
    -- the deviation bounds (Assumption 2), on the OUR bases at bAct := ourReadout:
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y)
        (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    (hdistN : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y)
        (ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W)
    -- the CARRIED Q_result bit read-off (PINNED at ourReadout; honest readout obligation):
    (hQpsi : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < nn + 1 →
      (Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 Pcount)
        (seedIn (x + 2 ^ nx * y) s)) (accBase4 + i)
        = (s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y).testBit i)
    (hfitPhi : ∀ x y s', x < 2 ^ nx → y < 2 ^ ny → s' < W →
      s' + ourBIdeal g h N x y < 2 ^ (nn + 1))
    (hfitPsi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y < 2 ^ (nn + 1))
    -- the CARRIED exponent-agreement extractor:
    (hExpAgree : ∀ x y x' y' s' s, x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
      (∀ p, p < dim →
          RealFullOverlap.ourPhiBodyOut accBase4 nn g h N d
            (fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 Pcount)
              (seedIn (x + 2 ^ nx * y) s)) x y s' p
        = (fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 Pcount)
            (seedIn (x' + 2 ^ nx * y') s)) x' y' s p) →
      x + 2 ^ nx * y = x' + 2 ^ nx * y')
    -- ==== the seedIn-structure inputs feeding the CLEAN seed-swap discharge ====
    -- (STEP C of CleanUpperChain: ourCleanP_psiSeedSwap_offQBand):
    (hbodySwap : GeneralPUpperChain.SwapOffQBand accBase4 nn
        (PerPrimeBodyFullRev.perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3))
    (hbwt : Gate.WellTyped dim (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 Pcount))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3 Pcount))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3 Pcount))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (e0Of : Nat → Nat)
    (hseed_scratch : ∀ (e s k : Nat), k < ellm → seedIn e s (scratch + k) = false)
    (he0lt : ∀ (e s : Nat), e0Of e < 2 ^ ellm)
    (hseed_dec : ∀ (e s : Nat), decodeExp eBase ellm (seedIn e s) = e0Of e)
    (hseed_agree : ∀ e s s', s < W → s' < W →
        ∀ p, ¬ (accBase4 ≤ p ∧ p < accBase4 + (nn + 1)) → seedIn e s' p = seedIn e s p) :
    1 - (ourRealFullOverlap dim accBase4 nn
          (fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 Pcount)
            (seedIn (x + 2 ^ nx * y) s)) g h N d nx ny W).re
        / ((2 : Real) ^ nx * (2 : Real) ^ ny)
      ≤ (eps : Real) / S := by
  -- the LITERAL CLEAN oracle output family.
  set psiOut : Nat → Nat → Nat → (Nat → Bool) :=
    fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 Pcount)
      (seedIn (x + 2 ^ nx * y) s) with hpsiDef
  -- ==== (a) DISCHARGE the pin's seed-swap-off-band premise (CLEAN body, no garbage). ====
  have hswap : RealFullOverlapDischarge.OurPsiSeedSwapOffQBand accBase4 nn psiOut nx ny W := by
    rw [hpsiDef]
    exact ourCleanP_psiSeedSwap_offQBand eBase scratch ellm dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 Pcount
      seedIn nx ny W hbodySwap hbwt hbe hbs hdisj hdim
      e0Of hseed_scratch he0lt hseed_dec hseed_agree
  -- ==== (b) BUILD the UNCONDITIONAL pin (hswap DISCHARGED, no seed-swap hypothesis). ====
  -- ★ THE AMBIENT DIMENSION IS THE ACCUMULATOR REGISTER `2^(nn+1)`, and the window fits are
  -- DERIVED from the seed-swept fits the signature already carried -- so `hfa`/`hfb` are no longer
  -- hypotheses at all.  Before the repair they were bounded by `N / 2^t`, the same quantity
  -- `hmask` scales, which made the whole bundle unsatisfiable.
  have hfaD : ∀ x y, x < 2 ^ nx → y < 2 ^ ny → ourBIdeal g h N x y + W ≤ 2 ^ (nn + 1) :=
    fun x y hx hy => RealFullOverlap.fit_of_seedFit hW (fun s hs => hfitPhi x y s hx hy hs)
  have hfbD : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ 2 ^ (nn + 1) :=
    fun x y hx hy => RealFullOverlap.fit_of_seedFit hW (fun s hs => hfitPsi x y s hx hy hs)
  have hpin : RealFullOverlap.RealFullOverlapPin dim accBase4 nn psiOut
      Pcount w4 numWin4 trunc accResult Tf yOf g h N d (2 ^ (nn + 1)) nx ny W :=
    our_realFullOverlap_pin_holds_clean dim accBase4 nn psiOut
      Pcount w4 numWin4 trunc accResult Tf yOf g h N d nx ny W hW hband hdist
      hQpsi hfitPhi hfitPsi hswap hExpAgree
  -- ==== (c) CONSUME the pin -> the deficit on the raw double-superposition overlap. ====
  have hdefRaw := ourRealOverlap_hov_deficit_of_pin dim accBase4 nn psiOut
    Pcount w4 numWin4 trunc accResult Tf yOf g h N d (2 ^ (nn + 1)) t nx ny W S eps
    hW hNq hS hfaD hfbD hdist hdistN hmask hpin
  -- ==== (d) bridge the pin's raw-sum LHS to `ourRealFullOverlap` (a rfl). ====
  rw [ourRealFullOverlap_eq_pin_lhs dim accBase4 nn psiOut g h N d nx ny W]
  exact hdefRaw

/-============================================================================
  (2) -- THE HEADLINE with `hdef` DISCHARGED by the pin.

  Restates `CleanHovReconcile.ourEH_end_to_end_clean_reconciled`, but with `hdef`
  DISCHARGED (a `have`, NOT a hypothesis) via `ourClean_hdef_from_pin` -- which BUILDS
  the UNCONDITIONAL pin (`our_realFullOverlap_pin_holds_clean`, with `hswap` DISCHARGED
  via `ourCleanP_psiSeedSwap_offQBand`) and CONSUMES it
  (`ourRealOverlap_hov_deficit_of_pin`).  The residual carried hypotheses are the
  deviation bounds (Assumption 2), the Q_result read-off `hQpsi`, the exponent
  extractor `hExpAgree`, the seedIn-structure inputs, and EH's own carried
  `hphi`/`hev_phi`/`hnorm` -- and the pin's seed-swap is DISCHARGED.
============================================================================-/

/-- **(2) THE HEADLINE -- CLEAN-ORACLE EH-WELDED SHOR END-TO-END, `hdef` DISCHARGED BY
    THE UNCONDITIONAL PIN.**  Identical conclusion to
    `CleanHovReconcile.ourEH_end_to_end_clean_reconciled` (OUR CLEAN mass at
    `ourReadout` AND factoring), but the overlap deficit `hdef` is no longer a bare
    hypothesis: it is DISCHARGED by `ourClean_hdef_from_pin`, which BUILDS the pin
    (`our_realFullOverlap_pin_holds_clean`) -- its last premise `OurPsiSeedSwapOffQBand`
    DISCHARGED via `ourCleanP_psiSeedSwap_offQBand` (the CLEAN body's genuine
    seed-independence THEOREM) -- and CONSUMES it (`ourRealOverlap_hov_deficit_of_pin`).

    So the end-to-end GENUINELY CONSUMES the UNCONDITIONAL pin.  Residual carried
    hypotheses (honest residual): the deviation bounds `hfa`/`hfb`/`hdist`/`hdistN`/
    `hmask` (Assumption 2), the Q_result read-off `hQpsi` and exponent extractor
    `hExpAgree` (the honest readout / injectivity obligations), the seedIn-structure
    inputs (`hbodySwap`/`hdisj`/`hdimEllm`/`e0Of`/`hseed_scratch`/`he0lt`/`hseed_dec`/
    `hseed_agree`) feeding `ourCleanP_psiSeedSwap_offQBand`, EH's own carried
    `hphi`/`hev_phi`/`hnorm`, and the reused / proven-plumbing WellTyped/Avoids/fit +
    ideal-mass floor + factoring data.  The pin's seed-swap `hswap` is DISCHARGED (no
    longer a bare assumption).

    ** THE CONCLUSION STAYS ON OUR `ourWeldedTauSuccessMass
    (ourWeldedUniformState_clean ...)` AT `ourReadout`. **  General `w4`, `P`. -/
theorem ourEH_end_to_end_clean_via_pin
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (accResult : Nat) (yOf : Nat → Nat)
    (g h N ell m d tau Delta tE S eps t : Nat) (p q : Nat) (idealFloor : Real)
    (hnxy : nx = ell + m) (hny : ny = ell)
    (hell : 1 ≤ ell) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (htautE : tE + tau ≤ m) (hmld : m ≤ ell + Delta)
    (hphi : Finset.sum Finset.univ (fun i =>
        Complex.normSq (CleanHovReconcile.ourPhiUnitFn eBase nx ny dim accBase4 nn psiOut g h N d ell m W i)) = 1)
    (hev_phi : FormalRV.Audit.Gidney2025.EHEndToEnd.OurTauEventPhi
        (FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourCleanTauEvent dim eBase ell m d tau
          (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
        (CleanHovReconcile.ourPhiUnitFn eBase nx ny dim accBase4 nn psiOut g h N d ell m W) ell m d tau
        (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
    (hnorm : ∑ i : Fin (2 ^ dim),
        Complex.normSq
          ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (ehUniformAmp ell m (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s)) i 0) = 1)
    (hnx : 0 < nx) (hnyp : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hpsiOut : ∀ x y s, psiOut x y s
        = Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
          (seedIn (x + 2 ^ nx * y) s))
    -- ==== the pin-building inputs feeding `ourClean_hdef_from_pin` (replaces bare hdef) ====
    (hW : 0 < W) (hNq : 0 < N / 2 ^ t) (hS0 : 0 < S)
    (hband : accBase4 + (nn + 1) ≤ dim)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct P w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    (hdistN : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct P w4 numWin4 trunc accResult Tf yOf d x y)
        ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W)
    (hQpsi : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < nn + 1 →
      (Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
        (seedIn (x + 2 ^ nx * y) s)) (accBase4 + i)
        = (s + ourBAct P w4 numWin4 trunc accResult Tf yOf d x y).testBit i)
    (hfitPhi : ∀ x y s', x < 2 ^ nx → y < 2 ^ ny → s' < W →
      s' + ourBIdeal g h N x y < 2 ^ (nn + 1))
    (hfitPsi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + ourBAct P w4 numWin4 trunc accResult Tf yOf d x y < 2 ^ (nn + 1))
    (hExpAgree : ∀ x y x' y' s' s, x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
      (∀ p, p < dim →
          RealFullOverlap.ourPhiBodyOut accBase4 nn g h N d
            (fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
              (seedIn (x + 2 ^ nx * y) s)) x y s' p
        = (fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
            (seedIn (x' + 2 ^ nx * y') s)) x' y' s p) →
      x + 2 ^ nx * y = x' + 2 ^ nx * y')
    (hbodySwap : GeneralPUpperChain.SwapOffQBand accBase4 nn
        (PerPrimeBodyFullRev.perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3))
    (hdisj : eBase + (nx + ny) ≤ scratch) (hdimEllm : scratch + (nx + ny) ≤ dim)
    (e0Of : Nat → Nat)
    (hseed_scratch : ∀ (e s k : Nat), k < nx + ny → seedIn e s (scratch + k) = false)
    (he0lt : ∀ (e s : Nat), e0Of e < 2 ^ (nx + ny))
    (hseed_dec : ∀ (e s : Nat), decodeExp eBase (nx + ny) (seedIn e s) = e0Of e)
    (hseed_agree : ∀ e s s', s < W → s' < W →
        ∀ p, ¬ (accBase4 ≤ p ∧ p < accBase4 + (nn + 1)) → seedIn e s' p = seedIn e s p)
    (hfloor_pos : 0 < idealFloor)
    (hfloor_le : idealFloor ≤ FormalRV.CFS.idealTauPlusSuccessMass ell m d tau
        (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
    (hdev_small : 2 * Real.sqrt (2 * ((eps : Real) / S)) ≤ idealFloor)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ FormalRV.Audit.Gidney2025.EHEndToEnd.ourWeldedTauSuccessMass dim eBase ell m d tau
            (ourWeldedUniformState_clean eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
              (ehUniformAmp ell m) W seedIn)
            (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  -- DISCHARGE hdef via the pin (a have, NOT a hypothesis).  First on the LITERAL oracle.
  have hdefLit := ourClean_hdef_from_pin eBase scratch (nx + ny) dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P seedIn accResult yOf
    g h N d t nx ny W S eps hW hNq hS0 hband hdist hdistN hmask
    hQpsi hfitPhi hfitPsi hExpAgree hbodySwap hbwt hbe hbs hdisj hdimEllm
    e0Of hseed_scratch he0lt hseed_dec hseed_agree
  -- psiOut = the LITERAL oracle (pointwise, by hpsiOut), so their ourRealFullOverlaps agree.
  have hpsiEq : psiOut
      = fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
          (seedIn (x + 2 ^ nx * y) s) := by
    funext x y s; exact hpsiOut x y s
  -- transport the deficit onto psiOut.
  have hdef : 1 - (ourRealFullOverlap dim accBase4 nn psiOut g h N d nx ny W).re
      / ((2 : Real) ^ nx * (2 : Real) ^ ny) ≤ (eps : Real) / S := by
    rw [hpsiEq]; exact hdefLit
  -- forward everything (with hdef DISCHARGED) to the reconciled headline.
  exact ourEH_end_to_end_clean_reconciled eBase scratch nx ny dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P W seedIn psiOut accBase4 nn
    g h N ell m d tau Delta tE S eps p q idealFloor hnxy hny
    hell hd0 hdlt htautE hmld hphi hev_phi hnorm
    hnx hnyp hfit hdimpos hdisj_e hdim_e hbwt hbe hbs hpsiOut hdef
    hfloor_pos hfloor_le hdev_small hd hNpq hp hq

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.CleanEndToEndViaPin.ourClean_hdef_from_pin
#verify_clean FormalRV.Audit.Gidney2025.CleanEndToEndViaPin.ourEH_end_to_end_clean_via_pin

#print axioms FormalRV.Audit.Gidney2025.CleanEndToEndViaPin.ourClean_hdef_from_pin
#print axioms FormalRV.Audit.Gidney2025.CleanEndToEndViaPin.ourEH_end_to_end_clean_via_pin

end FormalRV.Audit.Gidney2025.CleanEndToEndViaPin
