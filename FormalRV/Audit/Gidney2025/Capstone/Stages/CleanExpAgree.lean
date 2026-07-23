/-
  FormalRV.Audit.Gidney2025.CleanExpAgree
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: PROVE the `hExpAgree` shape for the
  CLEAN oracle, so the via-pin end-to-end's carried `hExpAgree` hypothesis becomes a
  CITABLE LEMMA (`ourClean_hExpAgree`) instead of a bare assumption.

  ## What `hExpAgree` is

  In `CleanEndToEndViaPin.ourEH_end_to_end_clean_via_pin`, `hExpAgree` is the
  exponent-agreement EXTRACTOR: for the clean oracle output
      `psiOut x y s := Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx+ny) ...)
                         (seedIn (x + 2^nx*y) s)`,
  if the mirror-phi ideal `ourPhiBodyOut ... psiOut x y s'` agrees with `psiOut x' y' s`
  at EVERY wire `p < dim`, then the exponent indices agree: `x + 2^nx*y = x' + 2^nx*y'`.

  ## The ROUTE (mechanical, compose existing lemmas)

  The exponent register `[eBase, eBase + (nx+ny))` lives OFF the Q_result band
  `[accBase, accBase + (nn+1))` (layout: `eBase + (nx+ny) <= scratch` and `accBase`'s
  band is inside `[0, dim)` below the exponent window in the actual layout; here we
  carry `hExpOffQ` -- the exponent window is disjoint from the Q_result band -- as an
  explicit layout hypothesis, discharged by the concrete bases).

    1. `RealFullOverlap.ourPhiBodyOut_agrees_off_qresult` -- OFF the Q_result band,
       `ourPhiBodyOut ... psiOut x y s'` IS `psiOut x y s'`.  So on the exponent window
       the phi side equals the raw oracle output.

    2. The CLEAN oracle PRESERVES the exponent register:  the multiplexer
       `ourSelectEHModexpFullRevFoldOf` COLLAPSES (via `selectGate_applyNat_eq_branch`)
       to the CLEAN |P|-fold branch `perPrimeBodyFullRevFold`, which AVOIDS the exponent
       register (`perPrimeBodyFullRevFold_avoids_exponent`).  Hence
       `decodeExp eBase (nx+ny) (psiOut x y s) = decodeExp eBase (nx+ny) (seedIn (x+2^nx*y) s)`
       (via `decodeExp_congr`) `= x + 2^nx*y` (via the carried seed decode `hseed_dec`).
       This is `ourClean_exp_decode_preserved`, a mirror of
       `SelectTruncEHModexp.selectTruncEHModexpOf_exp_preserved`.

    3. Chaining:  the hypothesis gives agreement of the two phi/psi outputs at every
       `p < dim`, in particular on the exponent window `eBase + k` (`k < nx+ny`, needs
       `eBase + (nx+ny) <= dim`).  Via (1) this transfers to agreement of the two raw
       oracle outputs on the exponent window, so their `decodeExp`s agree
       (`decodeExp_congr`), and via (2) `x + 2^nx*y = x' + 2^nx*y'`.

  ## Carried hypotheses (all discharged by the concrete `selectTruncSeedInput` / bases)

    * the SELECT-collapse glue: branch `WellTyped dim` (`hbwt`), branch avoids exponent
      (`hbe`) / scratch (`hbs`), layout `eBase+(nx+ny) <= scratch` (`hdisj`),
      `scratch+(nx+ny) <= dim` (`hdimEllm`), seed scratch clean (`hseed_scratch`);
    * the seed exponent DECODE `hseed_dec : decodeExp eBase (nx+ny) (seedIn e s) = e`
      (for `e < 2^(nx+ny)`) -- discharged by `selectTruncSeedInput_decode`;
    * the exponent register is OFF the Q_result band (`hExpOffQ`) -- layout;
    * the exponent bounds `x + 2^nx*y < 2^(nx+ny)` (`hxybound`) -- discharged by
      `combinedExp_lt` / register-width bookkeeping;
    * `eBase + (nx+ny) <= dim` (`hfit`) -- layout.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no false
  weld, no `ourReadout = truncCleanReadout`.  ASCII-only comments.  General `w4`,
  general `P`.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.CleanUpperChain
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlap

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.CleanExpAgree

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS (Avoids selectGate selectGate_applyNat_eq_branch decodeExp decodeExp_congr
  applyNat_avoids wellTyped_avoids)
open FormalRV.Audit.Gidney2025.CleanUpperChain (ourSelectEHModexpFullRevFoldOf
  perPrimeBodyFullRevFold perPrimeBodyFullRevFold_avoids_exponent)
open FormalRV.Audit.Gidney2025.RealFullOverlap (ourPhiBodyOut ourPhiBodyOut_agrees_off_qresult)
open scoped BigOperators

/-============================================================================
  (I) -- THE CLEAN ORACLE PRESERVES THE EXPONENT REGISTER.

  Mirror of `SelectTruncEHModexp.selectTruncEHModexpOf_exp_preserved`: the multiplexer
  COLLAPSES to the CLEAN |P|-fold branch (`selectGate_applyNat_eq_branch`), which AVOIDS
  the exponent register (`perPrimeBodyFullRevFold_avoids_exponent`), so the decoded
  exponent is UNCHANGED = the seed's decoded exponent = `e` (`hseed_dec`).
============================================================================-/

/-- **[(I)] -- the CLEAN oracle PRESERVES the exponent decode.**  On a seed input
    `seedIn e s` whose exponent register decodes to `e` (`hseed_dec`, `e < 2^(nx+ny)`,
    scratch clean `hseed_scratch`), the CLEAN general-P multiplexer's output decodes its
    exponent register `[eBase, eBase+(nx+ny))` back to `e`.

    PROOF (compose):  `selectGate_applyNat_eq_branch` collapses the multiplexer to the
    constant CLEAN |P|-fold branch; that branch AVOIDS `eBase + k` for every `k`
    (`perPrimeBodyFullRevFold_avoids_exponent`, from `hbwt` + `hbe`), so `decodeExp_congr`
    gives its exponent decode = the seed's, and `hseed_dec` closes it.  Mirror of
    `selectTruncEHModexpOf_exp_preserved`. -/
theorem ourClean_exp_decode_preserved
    (eBase scratch dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 P : Nat) (nx ny : Nat)
    (seedIn : Nat → Nat → (Nat → Bool)) (e s : Nat)
    (he : e < 2 ^ (nx + ny))
    (hbwt : Gate.WellTyped dim (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hdisj : eBase + (nx + ny) ≤ scratch) (hdimEllm : scratch + (nx + ny) ≤ dim)
    (hseed_scratch : ∀ k, k < nx + ny → seedIn e s (scratch + k) = false)
    (hseed_dec : decodeExp eBase (nx + ny) (seedIn e s) = e) :
    decodeExp eBase (nx + ny)
        (Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
          (seedIn e s))
      = e := by
  -- (a) COLLAPSE the multiplexer to the constant CLEAN |P|-fold branch.
  have hbranch : Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
        (seedIn e s)
      = Gate.applyNat (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3 P)
          (seedIn e s) := by
    unfold ourSelectEHModexpFullRevFoldOf
    exact selectGate_applyNat_eq_branch eBase scratch (nx + ny) dim
      (fun _ => perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P)
      (fun _ => hbwt) (fun _ k => hbe k) (fun _ k => hbs k)
      hdisj hdimEllm (seedIn e s) hseed_scratch e he hseed_dec
  -- (b) the branch AVOIDS the exponent register, so its exponent decode = the seed's.
  rw [hbranch,
      decodeExp_congr eBase
        (Gate.applyNat (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
          numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3 P) (seedIn e s))
        (seedIn e s) (nx + ny)
        (fun k _ => applyNat_avoids (eBase + k)
          (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
            numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
            Tf trunc numWin4 w3 P) (seedIn e s) (hbe k))]
  exact hseed_dec

/-============================================================================
  (II) -- THE `hExpAgree` SHAPE, PROVEN.

  Given the phi/psi output agreement at every `p < dim`, restrict to the exponent
  window `eBase + k` (`k < nx+ny`); OFF the Q_result band both sides equal their raw
  oracle output (`ourPhiBodyOut_agrees_off_qresult`), so the two raw oracle outputs
  agree on the exponent window; `decodeExp_congr` + `ourClean_exp_decode_preserved`
  (both sides) force `x + 2^nx*y = x' + 2^nx*y'`.
============================================================================-/

/-- **★ THE `hExpAgree` HYPOTHESIS, PROVEN for the CLEAN oracle.**  Exactly the
    `hExpAgree` premise of `CleanEndToEndViaPin.ourEH_end_to_end_clean_via_pin`: for
    the clean oracle output `psiOut`, phi/psi output agreement at every wire forces the
    exponent indices to agree.

    PROOF (compose):  the agreement at `eBase + k` (`k < nx+ny <= dim` via `hfit`) plus
    `ourPhiBodyOut_agrees_off_qresult` (exponent window OFF the Q_result band, `hExpOffQ`)
    gives raw-oracle agreement on the exponent window; `decodeExp_congr` lifts it to
    equal exponent decodes; `ourClean_exp_decode_preserved` (both `(x,y,s')` and
    `(x',y',s)` sides) reads each decode back as the exponent index, so
    `x + 2^nx*y = x' + 2^nx*y'`. -/
theorem ourClean_hExpAgree
    (eBase scratch dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 P : Nat) (nx ny : Nat)
    (seedIn : Nat → Nat → (Nat → Bool))
    (g h N d : Nat)
    -- ==== the SELECT-collapse glue (mechanical; discharged by the concrete bases) ====
    (hbwt : Gate.WellTyped dim (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hdisj : eBase + (nx + ny) ≤ scratch) (hdimEllm : scratch + (nx + ny) ≤ dim)
    (hfit : eBase + (nx + ny) ≤ dim)
    -- ==== the exponent window is OFF the Q_result band (layout) ====
    (hExpOffQ : ∀ k, k < nx + ny → ¬ (accBase4 ≤ eBase + k ∧ eBase + k < accBase4 + (nn + 1)))
    -- ==== the seed exponent decode + scratch cleanliness (discharged by selectTruncSeedInput) ====
    (hseed_scratch : ∀ e s k, k < nx + ny → seedIn e s (scratch + k) = false)
    (hseed_dec : ∀ e s, e < 2 ^ (nx + ny) → decodeExp eBase (nx + ny) (seedIn e s) = e) :
    ∀ x y x' y' s' s, x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
      (∀ p, p < dim →
          ourPhiBodyOut accBase4 nn g h N d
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
      x + 2 ^ nx * y = x' + 2 ^ nx * y' := by
  intro x y x' y' s' s hx hy hx' hy' hagree
  -- the LITERAL clean oracle family.
  set psiOut : Nat → Nat → Nat → (Nat → Bool) :=
    fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
      (seedIn (x + 2 ^ nx * y) s) with hpsiDef
  -- exponent bounds (both indices fit `2^(nx+ny)`).
  have hxy : x + 2 ^ nx * y < 2 ^ (nx + ny) := by
    have hx2 : x + 2 ^ nx * y < 2 ^ nx + 2 ^ nx * y := by omega
    calc x + 2 ^ nx * y < 2 ^ nx + 2 ^ nx * y := hx2
      _ = 2 ^ nx * (y + 1) := by ring
      _ ≤ 2 ^ nx * 2 ^ ny := by
          apply Nat.mul_le_mul_left; omega
      _ = 2 ^ (nx + ny) := by rw [pow_add]
  have hxy' : x' + 2 ^ nx * y' < 2 ^ (nx + ny) := by
    have hx2 : x' + 2 ^ nx * y' < 2 ^ nx + 2 ^ nx * y' := by omega
    calc x' + 2 ^ nx * y' < 2 ^ nx + 2 ^ nx * y' := hx2
      _ = 2 ^ nx * (y' + 1) := by ring
      _ ≤ 2 ^ nx * 2 ^ ny := by
          apply Nat.mul_le_mul_left; omega
      _ = 2 ^ (nx + ny) := by rw [pow_add]
  -- (1) on the exponent window `eBase + k` (`k < nx+ny`), phi = raw oracle (both sides).
  --     Combine with the agreement hypothesis to get raw-oracle agreement there.
  have hraw : ∀ k, k < nx + ny →
      psiOut x y s' (eBase + k) = psiOut x' y' s (eBase + k) := by
    intro k hk
    have hpk : eBase + k < dim := by omega
    have hg := hagree (eBase + k) hpk
    -- phi(x,y,s') off Q_result band = psiOut x y s'
    have hphiL : ourPhiBodyOut accBase4 nn g h N d psiOut x y s' (eBase + k)
        = psiOut x y s' (eBase + k) :=
      ourPhiBodyOut_agrees_off_qresult accBase4 nn g h N d psiOut x y s' (eBase + k)
        (hExpOffQ k hk)
    -- rewrite the agreement hypothesis onto psiOut both sides.
    rw [hpsiDef] at hg ⊢
    rw [hphiL] at hg
    exact hg
  -- (2) their exponent DECODES agree (`decodeExp_congr`).
  have hdecEq : decodeExp eBase (nx + ny) (psiOut x y s')
      = decodeExp eBase (nx + ny) (psiOut x' y' s) :=
    decodeExp_congr eBase (psiOut x y s') (psiOut x' y' s) (nx + ny) hraw
  -- (3) each decode reads back the exponent index (`ourClean_exp_decode_preserved`).
  have hL : decodeExp eBase (nx + ny) (psiOut x y s') = x + 2 ^ nx * y := by
    rw [hpsiDef]
    exact ourClean_exp_decode_preserved eBase scratch dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P nx ny seedIn (x + 2 ^ nx * y) s'
      hxy hbwt hbe hbs hdisj hdimEllm
      (fun k hk => hseed_scratch (x + 2 ^ nx * y) s' k hk)
      (hseed_dec (x + 2 ^ nx * y) s' hxy)
  have hR : decodeExp eBase (nx + ny) (psiOut x' y' s) = x' + 2 ^ nx * y' := by
    rw [hpsiDef]
    exact ourClean_exp_decode_preserved eBase scratch dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P nx ny seedIn (x' + 2 ^ nx * y') s
      hxy' hbwt hbe hbs hdisj hdimEllm
      (fun k hk => hseed_scratch (x' + 2 ^ nx * y') s k hk)
      (hseed_dec (x' + 2 ^ nx * y') s hxy')
  -- (4) chain (2)+(3): equal decodes => equal exponent indices.
  rw [hL, hR] at hdecEq
  exact hdecEq

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.CleanExpAgree.ourClean_exp_decode_preserved
#verify_clean FormalRV.Audit.Gidney2025.CleanExpAgree.ourClean_hExpAgree

#print axioms FormalRV.Audit.Gidney2025.CleanExpAgree.ourClean_exp_decode_preserved
#print axioms FormalRV.Audit.Gidney2025.CleanExpAgree.ourClean_hExpAgree

end FormalRV.Audit.Gidney2025.CleanExpAgree
