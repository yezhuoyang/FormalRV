/-
  FormalRV.Audit.Gidney2025.CleanEndToEndFinal
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: the FINAL assembled headline.

  This file assembles ONE headline theorem `ourEH_end_to_end_clean_final` by
  instantiating the TARGET

      CleanPeakLaw.ourEH_end_to_end_clean_via_pin_hev_of_marginalIdentity

  at a CONCRETE high-band layout config (`accBase4 = dimBody`, `eBase = dimBody +
  (nn+1)`, `scratch = eBase + (nx+ny)`, `dim = scratch + (nx+ny)`, `nx = ell+m`,
  `ny = ell`) with `seedIn := ourCanonSeed` (`e0Of := (. % 2^(nx+ny))`), so that
  every DISCHARGEABLE hypothesis of the TARGET is supplied by a PIECE lemma
  (`ourPhiUnitFn_normSq_one` for `hphi`, `ourCanonSeed_input_normSq_one` for
  `hnorm`, `ourCleanFold_wellTyped_and_avoids` for `hbwt/hbe/hbs`,
  `ourCanonSeed_hQpsi` for `hQpsi`, `ourClean_hExpAgree` for `hExpAgree`,
  `perPrimeBodyFullRev_swapOffQBand_of_layout` for `hbodySwap`, `ourCanonSeed_*`
  for the seed-structure hyps) OR by `omega` (the layout side-conditions).

  The CONCLUSION is the TARGET's conclusion, UNWEAKENED: OUR CLEAN welded
  tau-success mass on `ourWeldedUniformState_clean ... ourCanonSeed` at
  `ourReadout`, AND the RSA factoring conjunct.

  ## HONEST residual hypothesis classes carried on `ourEH_end_to_end_clean_final`

    * number-theory / regime (the paper's own analytic content):
      `hell hd0 hdlt htautE hmld`, `hid` (the OUR peak law
      `OurPhiUnitMarginalIdentity`), `hNq hS0 hWfit hNquot`, the deviation
      bounds `hdist hdistN hmask`, `hfitPhi hfitPsi`, `hnw`, the floor facts
      `hfloor_pos hfloor_le hdev_small`, and the RSA facts `hd hNpq hp hq`.

      ⚠ UPDATED 2026-07-29.  `hfa`/`hfb` are GONE: they bounded the masked window against
      `N / 2^t`, the same quantity `hmask` scales, which made this theorem's bundle jointly
      unsatisfiable (`CleanChainVacuity.cleanChain_bundle_contradictory`).  The ambient dimension
      is now the accumulator register `2^(nn+1)` and the window fit is DERIVED from
      `hfitPhi`/`hfitPsi` via `RealFullOverlap.fit_of_seedFit`.  The order/fit facts `hsW hsfit`
      are also gone — they were DEAD (no proof step consumed them), and a dead hypothesis is
      vacuity risk with no benefit.

    * mechanical-frame (carried, exactly as the parent files carry them): the
      body WellTyped `hbody` + `h0body`, the per-prime step `hstepClean`, the
      seed FoldInv witness `hf`, the stage WellTypeds + `hloop4` for the body
      SwapOffQBand, and the internal-band placement bundle for `foldInv`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no
  false weld.  ASCII-only comments.  NOT wired into any aggregate root; does NOT
  edit any existing theorem (read + cite only).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.CleanPeakLaw
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanCanonSeed
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanBodyWellTyped
import FormalRV.Audit.Gidney2025.Capstone.CleanPhiNormSq
import FormalRV.Audit.Gidney2025.Capstone.Stages.CleanExpAgree

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.CleanEndToEndFinal

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.CFS
open FormalRV.CFS (decodeExp expBit ehUniformAmp)
open FormalRV.BQAlgo (decodeReg)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue (FoldInv)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold (cosetContrib)
open FormalRV.Audit.Gidney2025.SelectEHModexp (ourReadout)
open FormalRV.Audit.Gidney2025.RealFullOverlap (ourBAct ourBIdeal)
open FormalRV.Audit.Gidney2025.CleanUpperChain (ourSelectEHModexpFullRevFoldOf perPrimeBodyFullRevFold)
open FormalRV.Audit.Gidney2025.CleanCanonSeed (ourCanonSeed)
open FormalRV.CFS.EHCfsTarget (ehCfsTarget)
open scoped BigOperators

/-============================================================================
  Sec.0 -- two tiny bridge lemmas (decodeReg vs decodeExp; expBit under mod).
============================================================================-/

/-- `decodeReg (fun i => eBase + i) m f = decodeExp eBase m f` -- both fold the same
    little-endian digits from 0. -/
theorem decodeReg_eq_decodeExp (eBase m : Nat) (f : Nat → Bool) :
    decodeReg (fun i => eBase + i) m f = decodeExp eBase m f := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [FormalRV.Shor.WindowedCircuit.decodeReg_succ_eq, ih]
    rfl

/-- `expBit e k = expBit (e % 2^m) k` for `k < m` (the low `m` bits are unchanged by mod). -/
theorem expBit_mod (e m k : Nat) (hk : k < m) : expBit e k = expBit (e % 2 ^ m) k := by
  unfold FormalRV.CFS.expBit
  rw [← Nat.testBit_eq_decide_div_mod_eq, ← Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_mod_two_pow]
  simp [hk]

/-============================================================================
  Sec.1 -- THE FINAL ASSEMBLED HEADLINE.
============================================================================-/

set_option maxHeartbeats 1600000 in
/-- ★★★ **OUR CLEAN-ORACLE EH-WELDED SHOR END-TO-END + FACTORING, FULLY ASSEMBLED.**
    Instantiates `ourEH_end_to_end_clean_via_pin_hev_of_marginalIdentity` at the concrete
    high-band layout (`accBase4 = dimBody`, `eBase = dimBody + (nn+1)`, `scratch = eBase +
    (nx+ny)`, `dim = scratch + (nx+ny)`, `nx = ell+m`, `ny = ell`) with `seedIn :=
    ourCanonSeed` and `e0Of := (. % 2^(nx+ny))`, discharging `hphi/hnorm/hbwt/hbe/hbs/hQpsi/
    hExpAgree/hbodySwap` + the seed-structure hyps from PIECE lemmas and every layout
    side-condition by `omega`.  The conclusion is the TARGET's, unweakened. -/
theorem ourEH_end_to_end_clean_final
    (dimBody : Nat)
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (W : Nat)
    (yOf : Nat → Nat) (base0 : Nat → Bool)
    (g h N ell m d tau Delta tE S eps t : Nat) (p q : Nat) (idealFloor : Real)
    -- FoldInv internal step params (the same S/eSch threaded by hf/hstepClean):
    (S_fold eSch : Nat)
    -- ==== concrete-config equations ====
    -- ★★★★★ M4 REPAIR 2026-07-29 — `hacc4 : accBase4 = dimBody` DELETED.
    --
    -- It FORCED THE ORACLE TO COMPUTE NOTHING.  `hbody` at `numWin4 ≥ 1` puts
    -- `Gate.CX (accBase4 + nn) flagPos4` in the term (`Loop4FullRev.lean:337` →
    -- `ContigReduceFullRev.lean:381`), and `Gate.WellTyped` (`GateToUCom.lean:112`) then demands
    -- `accBase4 + nn < dimBody`.  With `accBase4 = dimBody` that is `dimBody + nn < dimBody` —
    -- impossible — so every model had `numWin4 = 0` and `ourReadout ≡ 0`.  Machine-checked in
    -- `CleanJointWitness.lean` §6 (`contigReduce_wellTyped_forces_acc_lt`,
    -- `loop4_window_impossible_under_hacc4`, `degenerate_readout_is_zero`).
    --
    -- ⚠ AND IT WAS A DEAD BINDER: `hacc4` occurred exactly once in this file — its own
    -- declaration.  No proof step consumed it, and the three `by omega` side conditions of
    -- `ourCleanFold_wellTyped_and_avoids` (`dimBody ≤ eBase`, `eBase + ellm ≤ scratch`,
    -- `scratch + ellm ≤ dim`) are all served by `heBase`/`hscr`/`hdimv`.  Same class as the
    -- `hsW`/`hsfit` dead binders removed earlier.
    --
    -- ★ REPLACED BY THE PROVIDER'S OWN LAYOUT CONDITION.  `CleanBodyWellTyped`'s
    -- `perPrimeBodyFullRev_wellTyped` supplies `accBase4 + (nn+1) ≤ flagPos4 < dimBody`, so under
    -- `hacc4` the capstone's own intended provider of `hbody` was INAPPLICABLE.  Carrying the
    -- provider's shape instead makes the layout consistent with a NONEMPTY loop4.
    (haccflag : accBase4 + (nn + 1) ≤ flagPos4)
    (hflagdim : flagPos4 < dimBody)
    (heBase : eBase = dimBody + (nn + 1))
    (hscr : scratch = eBase + (nx + ny))
    (hdimv : dim = scratch + (nx + ny))
    (hnxy : nx = ell + m) (hny : ny = ell)
    -- ==== number theory / regime ====
    (hell : 1 ≤ ell) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (htautE : tE + tau ≤ m) (hmld : m ≤ ell + Delta)
    (hid : FormalRV.Audit.Gidney2025.CleanPeakLaw.OurPhiUnitMarginalIdentity
        eBase nx ny dim accBase4 nn
        (fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
          (ourCanonSeed eBase (nx + ny) accBase4 nn base0 (x + 2 ^ nx * y) s))
        g h N d ell m W)
    (hW : 0 < W) (hWfit : W ≤ 2 ^ (nn + 1)) (hNq : 0 < N / 2 ^ t) (hS0 : 0 < S)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct P w4 numWin4 trunc 0 Tf yOf d x y) ≤ W)
    (hdistN : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (ourBIdeal g h N x y) (ourBAct P w4 numWin4 trunc 0 Tf yOf d x y) ≤ (N / 2 ^ t) * eps)
    (hmask : S * (N / 2 ^ t) ≤ W)
    (hfitPhi : ∀ x y s', x < 2 ^ nx → y < 2 ^ ny → s' < W →
      s' + ourBIdeal g h N x y < 2 ^ (nn + 1))
    (hfitPsi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + ourBAct P w4 numWin4 trunc 0 Tf yOf d x y < 2 ^ (nn + 1))
    (hfloor_pos : 0 < idealFloor)
    (hfloor_le : idealFloor ≤ FormalRV.CFS.idealTauPlusSuccessMass ell m d tau
        (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
    (hdev_small : 2 * Real.sqrt (2 * ((eps : Real) / S)) ≤ idealFloor)
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q)
    -- ==== the no-wrap readout fit (per (x,y)) ====
    (hnw : ∀ x y, ourReadout P w4 numWin4 trunc Tf yOf (x + d * y) + W ≤ trunc)
    -- ==== FoldInv value fit / order facts ====
    -- ==== base0 clean on the scratch band (for hseed_scratch) ====
    (hbase0_scratch : ∀ k, k < nx + ny → base0 (scratch + k) = false)
    -- ==== mechanical-frame: body WellTyped + step + fold-inv witness ====
    (h0body : 0 < dimBody)
    (hbody : Gate.WellTyped dimBody
        (FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3))
    (hstepClean : ∀ x y, ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S_fold w3 eSch acc g0 →
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S_fold w3 eSch
          ((acc + cosetContrib w4 (yOf (x + d * y)) numWin4 Tf trunc) % trunc)
          (Gate.applyNat (FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
            Tf trunc numWin4 w3) g0))
    (hf : ∀ x y s, s < W →
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S_fold w3 eSch s
          (ourCanonSeed eBase (nx + ny) accBase4 nn base0 (x + 2 ^ nx * y) s))
    -- ==== mechanical-frame: body SwapOffQBand stage witnesses ====
    (dimL1 dimL2 dimL3 : Nat)
    (hL1below : dimL1 ≤ accBase4) (hL2below : dimL2 ≤ accBase4) (hL3below : dimL3 ≤ accBase4)
    (hL1wt : Gate.WellTyped dimL1
        (FormalRV.Audit.Gidney2025.PerPrimeBodyRev.rowLoop1ContigRev
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hL2wt : Gate.WellTyped dimL2
        (FormalRV.Audit.Gidney2025.RealModexpLoop2Contig.rowLoop2Contig dlogBase addBase bits nlow p3))
    (hL3wt : Gate.WellTyped dimL3
        (FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.rowLoop3Rev
          w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hU3wt : Gate.WellTyped dimL3
        (FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.unloop3Contig
          w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hU2wt : Gate.WellTyped dimL2
        (FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig.unloop2Contig dlogBase addBase bits nlow p3))
    (hcp_band_lo : accBase4 + (nn + 1) ≤ qResBase)
    (hcp_src_lo : srcBase + numWin4 * w4 ≤ accBase4 ∨ accBase4 + (nn + 1) ≤ srcBase)
    (hloop4 : FormalRV.Audit.Gidney2025.GeneralPUpperChain.SwapOffQBand accBase4 nn
        (FormalRV.Audit.Gidney2025.Loop4FullRev.rowLoop4ContigFullRev
          w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4)) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ FormalRV.Audit.Gidney2025.EHEndToEnd.ourWeldedTauSuccessMass dim eBase ell m d tau
            (FormalRV.Audit.Gidney2025.CleanPeriodFinding.ourWeldedUniformState_clean
              eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
              (ehUniformAmp ell m) W
              (fun e s => ourCanonSeed eBase (nx + ny) accBase4 nn base0 e s))
            (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  -- the seed family, named once.
  set seedIn : Nat → Nat → (Nat → Bool) :=
    fun e s => ourCanonSeed eBase (nx + ny) accBase4 nn base0 e s with hseedDef
  -- the psi (oracle applied to seed), named once.
  set psiOut : Nat → Nat → Nat → (Nat → Bool) :=
    fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
      (seedIn (x + 2 ^ nx * y) s) with hpsiDef
  -- ===== PIECE: hbwt / hbe / hbs from ourCleanFold_wellTyped_and_avoids. =====
  obtain ⟨hbwt, hbe, hbs⟩ :=
    FormalRV.Audit.Gidney2025.CleanBodyWellTyped.ourCleanFold_wellTyped_and_avoids
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P dimBody eBase scratch (nx + ny) dim h0body hbody
      (by omega) (by omega) (by omega)
  -- ===== hseed_scratch : the seed scratch band is clean. =====
  have hseed_scratch : ∀ (e s k : Nat), k < nx + ny → seedIn e s (scratch + k) = false := by
    have := FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_scratch
      eBase (nx + ny) accBase4 nn scratch base0
      (fun k hk => by omega) (fun k hk => by omega) hbase0_scratch
    intro e s k hk
    exact this e s k hk
  -- ===== e0Of and hseed_dec (mod form). =====
  have hseed_dec : ∀ (e s : Nat),
      decodeExp eBase (nx + ny) (seedIn e s) = e % 2 ^ (nx + ny) := by
    intro e s
    rw [hseedDef]
    -- decodeExp eBase (nx+ny) (ourCanonSeed ... e s) = e % 2^(nx+ny)
    refine FormalRV.CFS.decodeExp_of_expBits eBase (nx + ny) (e % 2 ^ (nx + ny))
      (ourCanonSeed eBase (nx + ny) accBase4 nn base0 e s)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) (fun k hk => ?_)
    rw [FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_onExp
        eBase (nx + ny) accBase4 nn base0 e s k hk (fun i hi => by omega)]
    exact expBit_mod e (nx + ny) k hk
  have he0lt : ∀ (e s : Nat), (fun e => e % 2 ^ (nx + ny)) e < 2 ^ (nx + ny) :=
    fun e s => Nat.mod_lt _ (Nat.two_pow_pos _)
  -- ===== hseed_agree =====
  have hseed_agree : ∀ e s s', s < W → s' < W →
      ∀ pp, ¬ (accBase4 ≤ pp ∧ pp < accBase4 + (nn + 1)) → seedIn e s' pp = seedIn e s pp := by
    intro e s s' hs hs' pp hpp
    rw [hseedDef]
    exact FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_agree
      eBase (nx + ny) accBase4 nn base0 W e s s' hs hs' pp hpp
  -- ===== hphi via ourPhiUnitFn_normSq_one. =====
  have hpsiExp : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      decodeReg (fun k => eBase + k) (nx + ny) (psiOut x y s) = x + 2 ^ nx * y := by
    intro x y s hx hy hs
    rw [decodeReg_eq_decodeExp, hpsiDef]
    -- decodeExp eBase (nx+ny) (applyNat oracle (seedIn (x+2^nx*y) s)) = x+2^nx*y
    have he : x + 2 ^ nx * y < 2 ^ (nx + ny) :=
      FormalRV.CFS.encode_lt nx ny x y hx hy
    have hpres := FormalRV.Audit.Gidney2025.CleanExpAgree.ourClean_exp_decode_preserved
      eBase scratch dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P nx ny seedIn (x + 2 ^ nx * y) s
      he hbwt hbe hbs (by omega) (by omega)
      (fun k hk => hseed_scratch (x + 2 ^ nx * y) s k hk)
      (by rw [hseed_dec (x + 2 ^ nx * y) s, Nat.mod_eq_of_lt he])
    exact hpres
  have hphi : Finset.sum Finset.univ (fun i =>
      Complex.normSq (FormalRV.Audit.Gidney2025.CleanHovReconcile.ourPhiUnitFn
        eBase nx ny dim accBase4 nn psiOut g h N d ell m W i)) = 1 :=
    FormalRV.Audit.Gidney2025.CleanPhiNormSq.ourPhiUnitFn_normSq_one
      eBase nx ny dim accBase4 nn psiOut g h N d ell m W (fun k => eBase + k) hW
      (by omega) (by omega) hnxy hny (by omega) (by omega)
      (fun k hk => by dsimp only; omega) (fun k hk => by dsimp only; omega) hpsiExp
      (fun x y s hx hy hs => hfitPhi x y s hx hy hs)
  -- ===== hnorm via ourCanonSeed_input_normSq_one. =====
  have hnorm : ∑ i : Fin (2 ^ dim),
      Complex.normSq
        ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
            (ehUniformAmp ell m (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
              • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s)) i 0) = 1 := by
    rw [hseedDef, hnxy, hny]
    exact FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_input_normSq_one
      eBase ((ell + m) + ell) accBase4 nn dim ell m base0 W hW hWfit rfl
      (by omega) (by omega) (fun k hk => by omega)
  -- ===== hQpsi via ourCanonSeed_hQpsi. =====
  have hQpsi : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < nn + 1 →
      (Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
        (seedIn (x + 2 ^ nx * y) s)) (accBase4 + i)
        = (s + ourBAct P w4 numWin4 trunc 0 Tf yOf d x y).testBit i := by
    intro x y s i hx hy hs hi
    have he0 : x + 2 ^ nx * y < 2 ^ (nx + ny) := FormalRV.CFS.encode_lt nx ny x y hx hy
    exact FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_hQpsi
      eBase scratch (nx + ny) dim nx
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 (yOf (x + d * y)) S_fold eSch P yOf base0
      W s d x y i hs rfl (hnw x y) hi hbwt hbe hbs (by omega) (by omega) he0
      (FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_scratch
        eBase (nx + ny) accBase4 nn scratch base0
        (fun k hk => by omega) (fun k hk => by omega) hbase0_scratch (x + 2 ^ nx * y) s)
      (FormalRV.Audit.Gidney2025.CleanCanonSeed.ourCanonSeed_dec
        eBase (nx + ny) accBase4 nn base0 (fun i hi => by omega) (x + 2 ^ nx * y) s he0)
      (hstepClean x y)
      (hf x y s hs)
  -- ===== hExpAgree via ourClean_hExpAgree. =====
  have hExpAgree := FormalRV.Audit.Gidney2025.CleanExpAgree.ourClean_hExpAgree
    eBase scratch dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P nx ny seedIn g h N d
    hbwt hbe hbs (by omega) (by omega) (by omega)
    (fun k hk => by omega) hseed_scratch
    (fun e s he => by rw [hseed_dec e s, Nat.mod_eq_of_lt he])
  -- ===== hbodySwap via perPrimeBodyFullRev_swapOffQBand_of_layout. =====
  have hbodySwap :=
    FormalRV.Audit.Gidney2025.CleanBodyWellTyped.perPrimeBodyFullRev_swapOffQBand_of_layout
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 dimL1 hL1below hL1wt dimL2 hL2below hL2wt dimL3 hL3below hL3wt
      hU3wt hU2wt hcp_band_lo hcp_src_lo hloop4
  -- ===== forward everything to the TARGET. =====
  exact FormalRV.Audit.Gidney2025.CleanPeakLaw.ourEH_end_to_end_clean_via_pin_hev_of_marginalIdentity
    eBase scratch nx ny dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P W seedIn psiOut 0 yOf
    g h N ell m d tau Delta tE S eps t p q idealFloor hnxy hny
    hell hd0 hdlt htautE hmld hphi hid hnorm
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hbwt hbe hbs (fun x y s => rfl)
    hW hNq hS0 (by omega) hdist hdistN hmask hQpsi hfitPhi hfitPsi hExpAgree
    hbodySwap (by omega) (by omega) (fun e => e % 2 ^ (nx + ny))
    hseed_scratch he0lt hseed_dec hseed_agree
    hfloor_pos hfloor_le hdev_small hd hNpq hp hq

/-============================================================================
  VERIFICATION GATES -- headline axiom-clean {propext, Classical.choice, Quot.sound}.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.CleanEndToEndFinal.ourEH_end_to_end_clean_final

#print axioms FormalRV.Audit.Gidney2025.CleanEndToEndFinal.ourEH_end_to_end_clean_final

end FormalRV.Audit.Gidney2025.CleanEndToEndFinal
