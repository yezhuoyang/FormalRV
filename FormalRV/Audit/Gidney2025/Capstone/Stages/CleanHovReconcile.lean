/-
  FormalRV.Audit.Gidney2025.CleanHovReconcile
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: the FINAL honesty-close.

  This file PROVES the reconciliation obligation that `CleanEHEndToEnd`
  carries as the single named hypothesis `hrec` (`OurCleanHovReconciliation`).
  It is the EXACT OUR-CLEAN-oracle mirror of the EH-PROVEN
  `FormalRV.CFS.EHPhysIdealTauState.ehPhiUnit_welded_overlap_eq`
  (`EHPhysIdealTauState.lean:2543`).

  ## What is DELIVERED

    (1) `ourPsiState` -- the pre-readout branch-summed `f_to_vec` state of OUR
        ACTUAL oracle output `psiOut` (seed amplitude `ehAmp W = 1/sqrt W`).
        Mirror of `ehPsiState`.
    (2) `ourPhiState` -- the pre-readout branch-summed `f_to_vec` state of the
        mirror-phi `RealFullOverlap.ourPhiBodyOut ... psiOut`.  Mirror of
        `ehPhiState`.
    (3) `ourRealFullOverlap` -- `sum_i conj(ourPhiState) * ourPsiState`.  This IS
        the pin's f_to_vec superposition overlap (`RealFullOverlapPin`'s LHS)
        by definition, so `bigOverlap := ourRealFullOverlap` lines up with the
        pin.  Mirror of `ehRealFullOverlap`.
    (4) `ourQFTSuffix` (+ `ourQFTSuffix_wellTyped`) -- the readout suffix
        `bitrevX ; bitrevY ; twoRegIQFT` on OUR REUSED stages.  Mirror of
        `ehQFTSuffix`.
    (5) `ourWeldedUniformState_clean_eq_suffix_smul_psi` -- peels OUR CLEAN
        oracle off the welded circuit via `uc_eval_toUCom_acts_on_basis`:
        `ourWeldedUniformState_clean ... (ehUniformAmp ell m) W seedIn
           = uc_eval(ourQFTSuffix) * (ehUnifScalar . ourPsiState)`.
        Mirror of `ehWeldedUniformState_eq_suffix_smul_psi`.
    (6) `ourPhiPostState` / `ourPhiUnitFn` -- the post-readout raw / unit ideal
        phi.  Mirror of `ehPhiPostState` / `ehPhiUnitFn`.
    (7) ★ `ourClean_hov_reconciliation_holds` -- PROVES
        `CleanEHEndToEnd.OurCleanHovReconciliation` for the OUR unit phi vs
        the OUR clean welded state, i.e.
          `sum_i Re(conj(ourPhiUnitFn i) * ourWeldedUniformState_clean_i)
             = (ourRealFullOverlap).re / (2^nx * 2^ny)`.
        Mirror of `ehPhiUnit_welded_overlap_eq` EXACTLY (suffix peel + per-term
        `conj(c a)(c b) = |c|^2 conj(a) b` + `sum_inner_re_uc_eval_preserved`
        (generic unitary transport) + `ehUnifScalar_normSq_eq_invM`).  NO peak
        law; NO false weld.  THE PRIMARY DELIVERABLE.
    (8) `ourEH_end_to_end_clean_reconciled` -- restates
        `CleanEHEndToEnd.ourEH_end_to_end_clean` with `phiIdeal :=
        ourPhiUnitFn`, `bigOverlap := ourRealFullOverlap`, `amp :=
        ehUniformAmp ell m` (= `ehUnifScalar` as a constant function), and `hrec`
        DISCHARGED by (7) (a `have`, NOT a hypothesis).  The reconciliation is no
        longer a carried obligation.

  ## HONEST STATUS of the `hphi` bonus (`ourPhiUnitFn_normSq_one`)

  The EH analogue `ehPhiUnitFn_normSq_one` relies on `ehPhiState_normSq_eq_M`
  (phi-body injectivity + Parseval, `basis_sum_normSq_weighted`).  The OUR-side
  analogue would need `ourPhiState normSq = 2^nx * 2^ny` via the injectivity of
  `ourPhiBodyOut ... psiOut` funbools, which depends on the CONCRETE `psiOut`
  (its exponent-register decode + Q_result read-off) -- the general `psiOut`
  family carried here does NOT expose that injectivity.  So this bonus is NOT
  closed; `hphi` (the ideal-normSq = 1) stays a carried hypothesis of
  `ourEH_end_to_end_clean_reconciled`, EXACTLY as EH's own `hphi` is carried in
  the pre-`_normSq_one` endpoint.  This is flagged, NOT faked.

  ## The primary claim

  `ourClean_hov_reconciliation_holds` PROVES `OurCleanHovReconciliation`, so the
  ONLY remaining honest residual of the reconciled end-to-end is the ideal-side
  `hphi`/`hev_phi` (EH's own carried obligations), the input Parseval `hnorm`
  (EH defers too), and the UNCONDITIONAL clean pin's deficit `hdef` (Assumption
  1/2, RNS, EHNoWrap through its side conditions).

  ** THE CONCLUSION STAYS ON OUR `ourWeldedTauSuccessMass
  (ourWeldedUniformState_clean ...)` AT `ourReadout` (NOT `truncCleanReadout`). **
  General `w4`, general `P` throughout.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no
  false weld, no `ourReadout = truncCleanReadout`.  ASCII-only comments.  NOT
  wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.CleanEHEndToEnd

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.CleanHovReconcile

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.CFS
open FormalRV.CFS (ehAmp ehUnifScalar ehUniformAmp
  ehUnifScalar_eq_ehUniformAmp ehUnifScalar_normSq_eq_invM)
open FormalRV.Audit.Gidney2025.RealFullOverlap (ourPhiBodyOut)
open FormalRV.Audit.Gidney2025.CleanPeriodFinding (ourWeldedUniformState_clean
  ourPeriodFindingCircuitBR_clean)
open FormalRV.Audit.Gidney2025.CleanUpperChain (ourSelectEHModexpFullRevFoldOf
  ourSelectEHModexpFullRevFoldOf_wellTyped)
open FormalRV.Audit.Gidney2025.PeriodFinding (ourExpBitReverseX ourExpBitReverseY
  ourTwoRegIQFTmid ourExpBitReverseX_wellTyped ourExpBitReverseY_wellTyped
  ourTwoRegIQFTmid_wellTyped)
open scoped BigOperators ComplexConjugate

/-============================================================================
  (1)-(3) -- the pre-readout OUR-circuit states + their overlap.

  These MIRROR `ehPsiState` / `ehPhiState` / `ehRealFullOverlap`, but on OUR
  ACTUAL oracle output `psiOut` (a general funbool family; the pin instantiates
  it as `Gate.applyNat CLEAN_ORACLE (seedIn ...)`) and OUR mirror-phi
  `RealFullOverlap.ourPhiBodyOut`.  Dimension is the FULL circuit `dim`.
============================================================================-/

/-- **(1)** OUR ACTUAL pre-readout state `psi` (oracle-output level): the branch
    sum (uniform seed amplitude `ehAmp W = 1/sqrt W`) of `f_to_vec` of OUR ACTUAL
    oracle output `psiOut`.  Mirror of `ehPsiState`. -/
noncomputable def ourPsiState (dim : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (nx ny W : Nat) : Matrix (Fin (2 ^ dim)) (Fin 1) Complex :=
  Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
    Finset.sum (Finset.range W) (fun s =>
      HSMul.hSMul (ehAmp W) (f_to_vec dim (psiOut x.val y.val s)))))

/-- **(2)** OUR mirror-phi pre-readout state `phi` (oracle-output level): the
    branch sum (uniform seed amplitude `ehAmp W`) of `f_to_vec` of OUR mirror-phi
    `ourPhiBodyOut accBase n g h N d psiOut`.  Mirror of `ehPhiState`. -/
noncomputable def ourPhiState (dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d : Nat) (nx ny W : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) Complex :=
  Finset.sum Finset.univ (fun x : Fin (2 ^ nx) => Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
    Finset.sum (Finset.range W) (fun s' =>
      HSMul.hSMul (ehAmp W)
        (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x.val y.val s')))))

/-- **(3)** OUR GENUINE real overlap object `<phi | psi>_{f_to_vec}` =
    `sum_i conj(ourPhiState i 0) * ourPsiState i 0`.  This IS the pin's
    f_to_vec superposition overlap (`RealFullOverlapPin`'s LHS) BY DEFINITION
    (`ourRealFullOverlap_eq_pin_lhs` below), so `bigOverlap := ourRealFullOverlap`
    lines up with `ourRealOverlap_hov_deficit_of_pin`.  Mirror of
    `ehRealFullOverlap`. -/
noncomputable def ourRealFullOverlap (dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d : Nat) (nx ny W : Nat) : Complex :=
  Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
    conj (ourPhiState dim accBase n psiOut g h N d nx ny W i 0)
      * ourPsiState dim psiOut nx ny W i 0)

/-- **(3a)** OUR real overlap is DEFINITIONALLY the pin's LHS superposition overlap.
    Confirms `bigOverlap := ourRealFullOverlap` is the SAME quantity the pin
    (`RealFullOverlapPin`) equates to `ourFullSeedOverlap` and the pin-deficit
    (`ourRealOverlap_hov_deficit_of_pin`) bounds -- NOT a re-assumed value. -/
theorem ourRealFullOverlap_eq_pin_lhs (dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d : Nat) (nx ny W : Nat) :
    ourRealFullOverlap dim accBase n psiOut g h N d nx ny W
      = Finset.sum Finset.univ (fun i : Fin (2 ^ dim) =>
          conj ((Finset.sum Finset.univ (fun x : Fin (2 ^ nx) =>
              Finset.sum Finset.univ (fun y : Fin (2 ^ ny) =>
                Finset.sum (Finset.range W) (fun s' =>
                  HSMul.hSMul (ehAmp W)
                    (f_to_vec dim (ourPhiBodyOut accBase n g h N d psiOut x.val y.val s')))))) i 0)
            * (Finset.sum Finset.univ (fun x' : Fin (2 ^ nx) =>
              Finset.sum Finset.univ (fun y' : Fin (2 ^ ny) =>
                Finset.sum (Finset.range W) (fun s =>
                  HSMul.hSMul (ehAmp W)
                    (f_to_vec dim (psiOut x'.val y'.val s))))) i 0)) :=
  rfl

/-============================================================================
  (4) -- the readout suffix `ourQFTSuffix` + well-typedness.

  MIRRORS `ehQFTSuffix` / `ehQFTSuffix_wellTyped`, on OUR REUSED readout stages
  (`ourExpBitReverseX/Y`, `ourTwoRegIQFTmid`).  This is EXACTLY the stage-tail of
  `ourPeriodFindingCircuitBR_clean`.
============================================================================-/

/-- **(4)** The QFT readout suffix of OUR CLEAN welded circuit:
    `x`-bit-reversal ; `y`-bit-reversal ; two-register IQFT.  By definition the
    operator applied to `ourPhiState` to build `ourPhiPostState`, and the residual
    after peeling the CLEAN oracle off `ourPeriodFindingCircuitBR_clean`.  REUSED
    stages, unchanged.  Mirror of `ehQFTSuffix`. -/
noncomputable def ourQFTSuffix (eBase nx ny dim : Nat) : FormalRV.Framework.BaseUCom dim :=
  UCom.seq (UCom.seq (ourExpBitReverseX eBase nx ny dim) (ourExpBitReverseY eBase nx ny dim))
    (ourTwoRegIQFTmid eBase nx ny dim)

/-- **(4)** `ourQFTSuffix` is well-typed (`bitrevX ; bitrevY ; IQFT`, each well-typed
    for `0<nx`, `0<ny`, and the exponent-window fit).  Mirror of
    `ehQFTSuffix_wellTyped`, using OUR REUSED stages' well-typedness. -/
theorem ourQFTSuffix_wellTyped (eBase nx ny dim : Nat) (hnx : 0 < nx) (hny : 0 < ny)
    (hfit : eBase + (nx + ny) ≤ dim) :
    UCom.WellTyped dim (ourQFTSuffix eBase nx ny dim) :=
  UCom.WellTyped.seq
    (UCom.WellTyped.seq (ourExpBitReverseX_wellTyped eBase nx ny dim hnx hfit)
      (ourExpBitReverseY_wellTyped eBase nx ny dim hny hfit))
    (ourTwoRegIQFTmid_wellTyped eBase nx ny dim hnx hny hfit)

/-============================================================================
  (5) -- peel the CLEAN oracle off the welded state.

  MIRRORS `ehWeldedUniformState_eq_suffix_smul_psi`: with `amp := ehUniformAmp ell m` (= `ehUnifScalar` as a constant function) the welded state factors
  as `uc_eval(ourQFTSuffix) * (ehUnifScalar . ourPsiState)`.  The oracle stage is
  peeled by `uc_eval_toUCom_acts_on_basis` fed `ourSelectEHModexpFullRevFoldOf_wellTyped`,
  and the per-term scalar `ehUnifScalar * (sqrt W)^{-1}` re-collects as
  `ehUnifScalar . (ehAmp W . f_to_vec psiOut)` using the hypothesis
  `hpsiOut : psiOut x y s = Gate.applyNat CLEAN_ORACLE (seedIn (x+2^nx*y) s)`.
============================================================================-/

/-- **(5)** `ourWeldedUniformState_clean ... (ehUniformAmp ell m) W seedIn =
    uc_eval(ourQFTSuffix) * (ehUnifScalar . ourPsiState)`.  Mirror of
    `ehWeldedUniformState_eq_suffix_smul_psi`.  Requires the CLEAN oracle's
    fold-level `Gate.WellTyped` bundle (for the basis bridge) and the concrete
    `psiOut = Gate.applyNat CLEAN_ORACLE (seedIn ...)` identification. -/
theorem ourWeldedUniformState_clean_eq_suffix_smul_psi
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (ell m : Nat) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hpsiOut : ∀ x y s, psiOut x y s
        = Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
          (seedIn (x + 2 ^ nx * y) s)) :
    ourWeldedUniformState_clean eBase scratch nx ny dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P (ehUniformAmp ell m) W seedIn
      = uc_eval (ourQFTSuffix eBase nx ny dim)
          * HSMul.hSMul (ehUnifScalar ell m) (ourPsiState dim psiOut nx ny W) := by
  -- the CLEAN oracle's Gate.WellTyped (for the basis bridge).
  have hwtO := ourSelectEHModexpFullRevFoldOf_wellTyped eBase scratch (nx + ny) dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
    hdimpos hdisj_e hdim_e hbwt hbe hbs
  unfold ourWeldedUniformState_clean
  -- circuitBR = ((oracle;bitrevX);bitrevY);IQFT ; peel the oracle off by matrix associativity.
  have hcirc : uc_eval (ourPeriodFindingCircuitBR_clean eBase scratch nx ny dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
      = uc_eval (ourQFTSuffix eBase nx ny dim)
          * uc_eval (Gate.toUCom dim
              (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
                w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
                p3 g_p g_pinv bits3 numWin3 numExpWin3
                w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
                tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)) := by
    unfold ourPeriodFindingCircuitBR_clean ourQFTSuffix
    show uc_eval (ourTwoRegIQFTmid eBase nx ny dim)
        * (uc_eval (ourExpBitReverseY eBase nx ny dim)
          * (uc_eval (ourExpBitReverseX eBase nx ny dim)
            * uc_eval (Gate.toUCom dim
                (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
                  w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
                  p3 g_p g_pinv bits3 numWin3 numExpWin3
                  w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
                  tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))))
      = uc_eval (ourTwoRegIQFTmid eBase nx ny dim)
          * (uc_eval (ourExpBitReverseY eBase nx ny dim)
            * uc_eval (ourExpBitReverseX eBase nx ny dim))
          * uc_eval (Gate.toUCom dim
              (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
                w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
                p3 g_p g_pinv bits3 numWin3 numExpWin3
                w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
                tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hcirc, Matrix.mul_assoc]
  congr 1
  -- goal: uc_eval(oracle) * (sum input) = ehUnifScalar . ourPsiState
  rw [Matrix.mul_sum]
  unfold ourPsiState
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Matrix.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Matrix.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis _ _ hwtO, hpsiOut x.val y.val s]
  -- per-term scalar re-collection: (ehUniformAmp * (sqrt W)^{-1}) . v = ehUnifScalar . (ehAmp W . v)
  show HSMul.hSMul (ehUniformAmp ell m (x.val + 2 ^ nx * y.val)
        * (Real.sqrt (W : Real) : Complex)⁻¹)
      (f_to_vec dim (Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
        (seedIn (x.val + 2 ^ nx * y.val) s)))
    = HSMul.hSMul (ehUnifScalar ell m) (HSMul.hSMul (ehAmp W)
        (f_to_vec dim (Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
          (seedIn (x.val + 2 ^ nx * y.val) s))))
  unfold ehAmp
  rw [smul_smul, ← ehUnifScalar_eq_ehUniformAmp ell m (x.val + 2 ^ nx * y.val)]

/-============================================================================
  (6) -- the post-readout raw / unit ideal phi.

  MIRRORS `ehPhiPostState` / `ehPhiUnitFn`.
============================================================================-/

/-- **(6)** OUR post-readout raw ideal phi state `ourPhiPostState =
    uc_eval(ourQFTSuffix) * ourPhiState`.  Mirror of `ehPhiPostState`. -/
noncomputable def ourPhiPostState (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d : Nat) (W : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) Complex :=
  uc_eval (ourQFTSuffix eBase nx ny dim)
    * ourPhiState dim accBase n psiOut g h N d nx ny W

/-- **(6)** `ourPhiPostState = uc_eval(ourQFTSuffix) * ourPhiState` -- by definition. -/
theorem ourPhiPostState_eq_suffix_mul (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d : Nat) (W : Nat) :
    ourPhiPostState eBase nx ny dim accBase n psiOut g h N d W
      = uc_eval (ourQFTSuffix eBase nx ny dim)
          * ourPhiState dim accBase n psiOut g h N d nx ny W := rfl

/-- **(6)** OUR UNIT-normalized post-readout ideal phi function `ourPhiUnitFn i =
    ehUnifScalar * ourPhiPostState i 0` -- the raw post-readout ideal phi scaled by
    the SAME uniform amplitude `ehUnifScalar` the welded state carries.  Mirror of
    `ehPhiUnitFn`. -/
noncomputable def ourPhiUnitFn (eBase nx ny dim : Nat) (accBase n : Nat)
    (psiOut : Nat → Nat → Nat → (Nat → Bool)) (g h N d : Nat) (ell m W : Nat) :
    Fin (2 ^ dim) → Complex :=
  fun i => ehUnifScalar ell m
    * ourPhiPostState eBase nx ny dim accBase n psiOut g h N d W i 0

/-============================================================================
  (7) ★ THE PRIMARY DELIVERABLE -- `ourClean_hov_reconciliation_holds`.

  PROVES `CleanEHEndToEnd.OurCleanHovReconciliation` for the OUR unit ideal phi
  vs the OUR clean welded state.  EXACT mirror of `ehPhiUnit_welded_overlap_eq`.
============================================================================-/

/-- ★★★ **(7) THE PRIMARY DELIVERABLE -- the `/M <-> inner-product` RECONCILIATION,
    PROVEN.**  `CleanEHEndToEnd.OurCleanHovReconciliation dim nx ny
    (ourPhiUnitFn ...) (fun i => ourWeldedUniformState_clean ... i 0)
    (ourRealFullOverlap ...)`, i.e.
      `sum_i Re(conj(ourPhiUnitFn i) * ourWeldedUniformState_clean_i)
         = (ourRealFullOverlap).re / (2^nx * 2^ny)`
    when `nx = ell+m`, `ny = ell`.

    Proof MIRRORS `ehPhiUnit_welded_overlap_eq` EXACTLY:
      * `ourPhiUnitFn i = ehUnifScalar * (uc_eval(suffix) * ourPhiState) i 0`
        (def of `ourPhiUnitFn` / `ourPhiPostState`);
      * `ourWeldedUniformState_clean i 0 = ehUnifScalar * (uc_eval(suffix) *
        ourPsiState) i 0` (`ourWeldedUniformState_clean_eq_suffix_smul_psi` +
        `Matrix.mul_smul`);
      * per-term `conj(c*a)*(c*b) = |c|^2 * conj(a)*b`, summed, gives
        `|ehUnifScalar|^2 * sum_i Re(conj((suffix*phi)_i) * (suffix*psi)_i)`;
      * the well-typed suffix is UNITARY so `sum_inner_re_uc_eval_preserved`
        transports the sum back to `sum_i Re(conj(phi_i) * psi_i) =
        Re(ourRealFullOverlap)`;
      * `|ehUnifScalar|^2 = 1/(2^(ell+m)*2^ell) = 1/(2^nx*2^ny)`, giving
        `Re(ourRealFullOverlap)/(2^nx*2^ny)`.

    NO peak law, NO false weld.  `bigOverlap := ourRealFullOverlap` is the pin's
    genuine LHS (`ourRealFullOverlap_eq_pin_lhs`) -- the SAME quantity the pin
    bounds. -/
theorem ourClean_hov_reconciliation_holds
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (ell m : Nat) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (accBaseP nP g h N d : Nat)
    (hnxy : nx = ell + m) (hny : ny = ell)
    (hnx : 0 < nx) (hnyp : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hpsiOut : ∀ x y s, psiOut x y s
        = Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
          (seedIn (x + 2 ^ nx * y) s)) :
    FormalRV.Audit.Gidney2025.CleanEHEndToEnd.OurCleanHovReconciliation dim nx ny
      (ourPhiUnitFn eBase nx ny dim accBaseP nP psiOut g h N d ell m W)
      (fun i => ourWeldedUniformState_clean eBase scratch nx ny dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P (ehUniformAmp ell m) W seedIn i 0)
      (ourRealFullOverlap dim accBaseP nP psiOut g h N d nx ny W) := by
  unfold FormalRV.Audit.Gidney2025.CleanEHEndToEnd.OurCleanHovReconciliation
  -- the welded state as suffix * (ehUnifScalar . ourPsiState).
  have hwelded := ourWeldedUniformState_clean_eq_suffix_smul_psi eBase scratch nx ny dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P ell m W seedIn psiOut
    hdimpos hdisj_e hdim_e hbwt hbe hbs hpsiOut
  -- rewrite each term into the c * (suffix*state)_i shape.
  have hterm : ∀ i : Fin (2 ^ dim),
      (starRingEnd Complex
          (ourPhiUnitFn eBase nx ny dim accBaseP nP psiOut g h N d ell m W i)
          * ourWeldedUniformState_clean eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
              (ehUniformAmp ell m) W seedIn i 0).re
        = Complex.normSq (ehUnifScalar ell m)
          * (starRingEnd Complex
              ((uc_eval (ourQFTSuffix eBase nx ny dim)
                * ourPhiState dim accBaseP nP psiOut g h N d nx ny W) i 0)
              * (uc_eval (ourQFTSuffix eBase nx ny dim)
                * ourPsiState dim psiOut nx ny W) i 0).re := by
    intro i
    unfold ourPhiUnitFn
    rw [ourPhiPostState_eq_suffix_mul, hwelded, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    have hh : (starRingEnd Complex) (ehUnifScalar ell m
          * (uc_eval (ourQFTSuffix eBase nx ny dim)
            * ourPhiState dim accBaseP nP psiOut g h N d nx ny W) i 0)
        * (ehUnifScalar ell m
          * (uc_eval (ourQFTSuffix eBase nx ny dim)
            * ourPsiState dim psiOut nx ny W) i 0)
      = ((Complex.normSq (ehUnifScalar ell m) : Real) : Complex)
          * ((starRingEnd Complex)
              ((uc_eval (ourQFTSuffix eBase nx ny dim)
                * ourPhiState dim accBaseP nP psiOut g h N d nx ny W) i 0)
            * (uc_eval (ourQFTSuffix eBase nx ny dim)
                * ourPsiState dim psiOut nx ny W) i 0) := by
      rw [map_mul, Complex.normSq_eq_conj_mul_self]; ring
    rw [hh, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum,
    sum_inner_re_uc_eval_preserved (ourQFTSuffix eBase nx ny dim)
      (ourQFTSuffix_wellTyped eBase nx ny dim hnx hnyp hfit)
      (ourPhiState dim accBaseP nP psiOut g h N d nx ny W)
      (ourPsiState dim psiOut nx ny W)]
  -- normSq(ehUnifScalar) * Re(overlap) = Re(overlap)/(2^nx*2^ny); unfold ourRealFullOverlap re.
  rw [ehUnifScalar_normSq_eq_invM ell m, hnxy, hny]
  unfold ourRealFullOverlap
  rw [Complex.re_sum]
  ring

/-============================================================================
  (8) -- the RECONCILED end-to-end (`hrec` DISCHARGED).

  Restates `CleanEHEndToEnd.ourEH_end_to_end_clean` with `phiIdeal :=
  ourPhiUnitFn`, `bigOverlap := ourRealFullOverlap`, `amp := ehUniformAmp ell m`, and `hrec` DISCHARGED by (7) -- a `have`, NOT a hypothesis.
============================================================================-/

/-- **(8) THE RECONCILED HEADLINE -- OUR CLEAN-ORACLE EH-WELDED SHOR END-TO-END,
    RECONCILIATION DISCHARGED.**  Identical conclusion to
    `CleanEHEndToEnd.ourEH_end_to_end_clean` (OUR CLEAN mass at `ourReadout`
    AND factoring), with:
      * `phiIdeal := ourPhiUnitFn ...` (the concrete unit ideal phi),
      * `bigOverlap := ourRealFullOverlap ...` (the pin's genuine LHS overlap),
      * `amp := ehUniformAmp ell m`,
      * `hrec` (`OurCleanHovReconciliation`) DISCHARGED by
        `ourClean_hov_reconciliation_holds` -- a `have`, NOT a carried hypothesis.

    Remaining CARRIED hypotheses (honest residual, `hrec` GONE):
      * `hphi` (ideal normSq = 1) -- EH's own carried `hphi` (the `_normSq_one`
        bonus is not closed for the general `psiOut`; see header);
      * `hev_phi` (`OurTauEventPhi`) -- EH's own carried peak law;
      * `hdef` -- the UNCONDITIONAL clean pin deficit (Assumption 1/2, RNS,
        EHNoWrap through its side conditions);
      * `hnorm` (input Parseval) -- EH defers too;
      * the CLEAN oracle's fold-level WellTyped/Avoids bundle + fit, the
        `psiOut = applyNat CLEAN_ORACLE (seedIn ...)` identification (welds the pin
        overlap onto the welded state), the ideal-mass FLOOR + ideal-lattice side
        conditions + factoring data -- reused / proven-plumbing.

    ** THE CONCLUSION STAYS ON OUR `ourWeldedTauSuccessMass
    (ourWeldedUniformState_clean ...)` AT `ourReadout`. **  General `w4`, `P`. -/
theorem ourEH_end_to_end_clean_reconciled
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (accBaseP nP : Nat)
    (g h N ell m d tau Delta tE S eps : Nat) (p q : Nat) (idealFloor : Real)
    (hnxy : nx = ell + m) (hny : ny = ell)
    (hell : 1 ≤ ell) (hd0 : 0 < d) (hdlt : d < 2 ^ m) (htautE : tE + tau ≤ m) (hmld : m ≤ ell + Delta)
    -- carried ideal-side normalization + peak law (EH's own carried hphi/hev):
    (hphi : Finset.sum Finset.univ (fun i =>
        Complex.normSq (ourPhiUnitFn eBase nx ny dim accBaseP nP psiOut g h N d ell m W i)) = 1)
    (hev_phi : FormalRV.Audit.Gidney2025.EHEndToEnd.OurTauEventPhi
        (FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourCleanTauEvent dim eBase ell m d tau
          (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
        (ourPhiUnitFn eBase nx ny dim accBaseP nP psiOut g h N d ell m W) ell m d tau
        (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
    -- input-state normalization (deferred Parseval; carried, EXACTLY as the template):
    (hnorm : ∑ i : Fin (2 ^ dim),
        Complex.normSq
          ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (ehUniformAmp ell m (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s)) i 0) = 1)
    (hnx : 0 < nx) (hnyp : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    -- the pin overlap = welded-state overlap weld (psiOut = applyNat CLEAN_ORACLE (seedIn ...)):
    (hpsiOut : ∀ x y s, psiOut x y s
        = Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
          (seedIn (x + 2 ^ nx * y) s))
    -- the UNCONDITIONAL clean pin deficit (from ourRealOverlap_hov_deficit_of_pin fed the clean pin):
    (hdef : 1 - (ourRealFullOverlap dim accBaseP nP psiOut g h N d nx ny W).re
        / ((2 : Real) ^ nx * (2 : Real) ^ ny) ≤ (eps : Real) / S)
    -- positive ideal-mass FLOOR (paper eps-regime), at the concrete lattice-balanced set:
    (hfloor_pos : 0 < idealFloor)
    (hfloor_le : idealFloor ≤ FormalRV.CFS.idealTauPlusSuccessMass ell m d tau
        (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
    (hdev_small : 2 * Real.sqrt (2 * ((eps : Real) / S)) ≤ idealFloor)
    -- factoring data:
    (hd : d = p + q - 2) (hNpq : N = p * q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((1 - 2 * Real.sqrt (2 * ((eps : Real) / S)) / idealFloor)
          * (FormalRV.CFS.ekeraGoodFactor tau * FormalRV.CFS.ekeraBalancedFactor Delta tE tau)
        ≤ FormalRV.Audit.Gidney2025.EHEndToEnd.ourWeldedTauSuccessMass dim eBase ell m d tau
            (ourWeldedUniformState_clean eBase scratch nx ny dim
              w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
              p3 g_p g_pinv bits3 numWin3 numExpWin3
              w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
              (ehUniformAmp ell m) W seedIn)
            (FormalRV.CFS.idealBalancedJPlus ell m tE tau))
      ∧ (p * (d - p + 2) = N ∧ p * p + N = (d + 2) * p) := by
  -- DISCHARGE hrec via the PRIMARY DELIVERABLE (a have, NOT a hypothesis).
  have hrec := ourClean_hov_reconciliation_holds eBase scratch nx ny dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P ell m W seedIn psiOut
    accBaseP nP g h N d hnxy hny hnx hnyp hfit hdimpos hdisj_e hdim_e hbwt hbe hbs hpsiOut
  -- feed the reconciled hrec + the pin deficit into the CLEAN headline.
  exact FormalRV.Audit.Gidney2025.CleanEHEndToEnd.ourEH_end_to_end_clean
    eBase scratch nx ny dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
    (ehUniformAmp ell m) W seedIn
    g h N ell m d tau Delta tE S eps p q idealFloor hnxy hny
    hell hd0 hdlt htautE hmld
    (ourPhiUnitFn eBase nx ny dim accBaseP nP psiOut g h N d ell m W)
    hphi hev_phi hnorm
    hnx hnyp hfit hdimpos hdisj_e hdim_e hbwt hbe hbs
    (ourRealFullOverlap dim accBaseP nP psiOut g h N d nx ny W)
    hrec hdef hfloor_pos hfloor_le hdev_small hd hNpq hp hq

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.CleanHovReconcile.ourRealFullOverlap_eq_pin_lhs
#verify_clean FormalRV.Audit.Gidney2025.CleanHovReconcile.ourQFTSuffix_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanHovReconcile.ourWeldedUniformState_clean_eq_suffix_smul_psi
#verify_clean FormalRV.Audit.Gidney2025.CleanHovReconcile.ourPhiPostState_eq_suffix_mul
#verify_clean FormalRV.Audit.Gidney2025.CleanHovReconcile.ourClean_hov_reconciliation_holds
#verify_clean FormalRV.Audit.Gidney2025.CleanHovReconcile.ourEH_end_to_end_clean_reconciled

#print axioms FormalRV.Audit.Gidney2025.CleanHovReconcile.ourClean_hov_reconciliation_holds
#print axioms FormalRV.Audit.Gidney2025.CleanHovReconcile.ourEH_end_to_end_clean_reconciled

end FormalRV.Audit.Gidney2025.CleanHovReconcile
