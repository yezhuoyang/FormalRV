/-
  FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone — the GE2021-facing packaging of the
  Round-88 from-|0…0⟩ physical success capstone.
  ════════════════════════════════════════════════════════════════════════════

  This file is PACKAGING, not new mathematics.  It takes the kernel-clean Round-88 source theorem
  `EHMulFromZeroCapstone.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_zero_with_prepScratch`
  and:

   • specializes its free width/schedule parameters to the CANONICAL GE2021 exponent schedule
     (`wX := widthsOf (ℓ+m) wEmax`, `wY := widthsOf ℓ wEmax`, `nX := numWindows (ℓ+m) wEmax`,
     `nY := numWindows ℓ wEmax`, `restDim := 1 + 2·(wEmax+wMmax) + (cm+rest)`), so the `hwX/hwY/hnXeq/hnYeq`
     obligations become `rfl` and the register-dimension side conditions become pure `omega` facts;

   • bundles the remaining MECHANICAL side conditions (positivity, coprimality inverses, register-budget
     fits, footprint-width match) into ONE structure `EHMulConcreteSideConditions`, so the headline is
     reduced to that bundle PLUS the single ANALYTIC assumption `EHNoWrap S` (an order-size lower bound on
     the multiplicative order `r`, witnessed theorem-shaped by `ge2021_rsa_no_wrap_incompatible`).

  NO new oracle machinery, NO resource counting, NO abstract prepared-state wrapper: the wrapper's
  conclusion is the SAME `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin/2^cm))` bound on the LITERAL syntactic
  init+oracle+bit-reversal+adapter+QFT circuit from |0…0⟩ that the source theorem proves.

  ── QFT STATUS (GE2021 §"The quantum Fourier transform", arXiv:1905.09749, main.tex:525–533) ──────────────
  This success bound is proved on the COHERENT (ideal) two-register QFT `liftedTwoRegQFT`.  This is
  PAPER-FAITHFUL for the success analysis: GE2021 analyzes success on the IDEAL QFT, stating verbatim
  (main.tex:533):
    "Note furthermore that when we analyze the success probabilities of Shor's algorithms, and the various
     derivatives, we assume the use of an ideal QFT even though the implemented QFT is technically an
     approximation."
  The IMPLEMENTED QFT is semi-classical (main.tex:528–531: the QFT "can be implemented semi-classically …
  and interleaved with the controlled modular multiplications … these control qubits may be recycled …
  the cost of implementing the QFT is negligible").  So: the ideal QFT is used ONLY for the success analysis
  (which this bound matches, at the paper's own rigor); the semi-classical form is the RESOURCE
  implementation (its role is the recycled qubit count), and its equivalence to the ideal is GE2021's OWN
  stated ASSUMPTION (approximation error negligible) — NOT something GE2021 proves, and NOT claimed here.
  We therefore do NOT assert the implemented semi-classical circuit's success is proven; like the paper, that
  equivalence is assumed.  ("analyzed on ideal / implemented as approximation".)  The R94–R97 semi-classical
  lemmas (`semiClassical_measurement_deferral`, `ladderLift_deferral`, `controlled_Rz_comm`, the Born bridge
  `prob_partial_meas_eq_embed_density_diagonal`) are BEYOND-PAPER progress toward the exact equivalence the
  paper only assumes; they are kept, not deleted, and do NOT claim the full semi-classical = ideal equality.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulFromZeroCapstone
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone

-- Reuse the SAME opens as the source file so the conclusion type below is written verbatim.
open FormalRV.Framework (uc_eval kron_vec)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW prefixW_widthsOf widthsOf numWindows)
open FormalRV.SQIRPort (map_qubits)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (goodPairControls)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch liftPermLowFix
   adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_zero_with_prepScratch)

/-! ### DELIVERABLE 1 — the bundled mechanical side conditions. -/

/-- **The bundled mechanical side conditions** of the from-|0…0⟩ AtMul success capstone at the canonical
    GE2021 schedule.  These are all NON-ANALYTIC: positivity of the window widths / coset-band, the two
    modular-inverse relations `g·ginv ≡ 1`, `y_inv·y_inv_inv ≡ 1`, the register-budget fits, and the
    footprint-width match `eBaseDefaultVMul … = S.bits`.  None of them is `EHNoWrap`; the analytic
    order-size assumption is passed SEPARATELY to the headline. -/
structure EHMulConcreteSideConditions (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat) :
    Prop where
  hwEmax : 0 < wEmax
  hwMmax : 0 < wMmax
  hcm : 0 < cm
  hgg : S.g * ginv % S.N = 1
  hyi : S.y_inv * y_inv_inv % S.N = 1
  hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest)
  hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest)
  hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest)
  hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest)
  ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits

/-! ### DELIVERABLE 2 — the clean wrapper theorem (the headline). -/

/-- **★★★ THE CLEAN GE2021-FACING FROM-|0…0⟩ SUCCESS HEADLINE.**  At the canonical GE2021 exponent
    schedule (`wX = widthsOf (ℓ+m) wEmax`, `wY = widthsOf ℓ wEmax`, `nX = numWindows (ℓ+m) wEmax`,
    `nY = numWindows ℓ wEmax`, `restDim = 1 + 2·(wEmax+wMmax) + (cm+rest)`), running the LITERAL from-|0…0⟩
    initialization circuit `ehTwoBaseAtMulInitGateWithScratch`, then the partial-window AtMul oracle
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul`, the scratch-fixing wire swap `permState (liftPermLowFix
    (cosetBandSwapVMul …))`, the register cast, the control bit-reversal `flatControlBitReverse`, and the
    coherent two-register QFT `liftedTwoRegQFT` (all `map_qubits`-lifted over the `2·(cm+rest)` prep
    scratch), observes a good control outcome over `goodPairControls` with summed probability

      `≥ 1/8 − 2·(nY+nX)·√(4·(2·mulNumWin(cm+rest) wMmax / 2^cm))`,

    under the bundled mechanical side conditions `params` AND the single analytic order-size assumption
    `EHNoWrap S`.  This is `exact` on the Round-88 source theorem, with the non-bundled register/positivity
    hypotheses discharged from `params`/`S`; NO new math. -/
theorem ehMul_from_zero_prepScratch_success_concrete
    (S : EHWeldSetting) (wEmax wMmax cm rest ginv y_inv_inv : Nat)
    (params : EHMulConcreteSideConditions S wEmax wMmax cm rest ginv y_inv_inv)
    (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax))
        * Real.sqrt (4 * (1 * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S
            (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
          FormalRV.SQIRPort.prob_partial_meas
            (FormalRV.SQIRPort.basis_vector
              (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) x.val)
            (uc_eval (map_qubits (fun q => q)
                  (liftedTwoRegQFT
                    (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                    (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                    (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                : FormalRV.Framework.BaseUCom
                    (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                        + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                      + eBaseDefaultVMul wEmax wMmax (cm + rest))
                      + 2 * (cm + rest)))
              * (uc_eval (map_qubits (fun q => q)
                    (flatControlBitReverse
                      (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                      (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                      (eBaseDefaultVMul wEmax wMmax (cm + rest)))
                  : FormalRV.Framework.BaseUCom
                      (((prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                          + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))
                        + eBaseDefaultVMul wEmax wMmax (cm + rest))
                        + 2 * (cm + rest)))
                  * colReindex
                      (congrArg (· + 2 * (cm + rest))
                        (adapterDim_eqVMul wEmax wMmax (cm + rest)
                          (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                          (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)).symm)
                      (permState
                        (liftPermLowFix
                          (cosetBandSwapVMul wEmax wMmax (cm + rest)
                            (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                              + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                          (2 * (cm + rest)))
                        (uc_eval (map_qubits (fun q => q)
                              (FormalRV.BQAlgo.Gate.toUCom
                                (expTopIdxVMul wEmax wMmax (cm + rest)
                                  (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                                    + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                                (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N
                                  (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                                  (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                                  S.g ginv S.y_inv y_inv_inv)))
                          * (uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N
                                (1 + 2 * (wEmax + wMmax) + (cm + rest))
                                (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                                (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax)
                                (by have := params.hcm; omega) (lt_trans Nat.one_pos S.h_N) S.h_N
                                (by
                                  have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
                                  have hmul : S.N ≤ 2 ^ cm * S.N :=
                                    Nat.le_mul_of_pos_left S.N (by omega)
                                  have hb := params.hbudget
                                  have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by
                                    rw [Nat.sub_one_mul]; omega
                                  omega)
                                (by unfold totalTC eBaseDefaultVMul; omega))
                              * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                                    + (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                                      + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                                  + 2 * (cm + rest))))))) := by
  exact adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindowAtMul_from_zero_with_prepScratch
    S wEmax wMmax cm rest (1 + 2 * (wEmax + wMmax) + (cm + rest))
    (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
    (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) ginv y_inv_inv
    params.hwEmax params.hwMmax
    (by have := params.hwEmax; omega)                  -- hwEM : 0 < wEmax + wMmax
    (by have := params.hcm; omega)                     -- hb1 : 1 ≤ cm + rest
    (by                                                -- hnw : 0 < mulNumWin (cm+rest) wMmax
      unfold mulNumWin numWindows
      rcases Nat.eq_zero_or_pos ((cm + rest) % wMmax) with hmod | hmod
      · rw [if_pos hmod]
        have hdvd : wMmax ∣ (cm + rest) := Nat.dvd_of_mod_eq_zero hmod
        have hle : wMmax ≤ cm + rest := Nat.le_of_dvd (by have := params.hcm; omega) hdvd
        have := Nat.div_pos hle params.hwMmax
        omega
      · rw [if_neg (by omega)]; exact Nat.add_pos_right _ Nat.one_pos)
    params.hgg params.hyi params.hbudget params.hfit0 params.hfitAll params.hfitT params.ht
    hnw                                                -- hnw' : EHNoWrap S
    rfl rfl rfl rfl                                    -- hwX hwY hnXeq hnYeq
    params.hcm
    (lt_trans Nat.one_pos S.h_N)                       -- hN : 0 < S.N
    S.h_N                                              -- h1N : 1 < S.N
    (by                                                -- hbudget2 : 2^cm * S.N ≤ 2^(cm+rest)
      have h1 : 1 ≤ 2 ^ cm := Nat.one_le_two_pow
      have hmul : S.N ≤ 2 ^ cm * S.N := Nat.le_mul_of_pos_left S.N (by omega)
      have hb := params.hbudget
      have hkey : 2 ^ cm * S.N = S.N + (2 ^ cm - 1) * S.N := by
        rw [Nat.sub_one_mul]; omega
      omega)
    (by                                                -- hdim
      show 1 + ((cm + rest) + ((cm + rest) + (1 + 2 * (wEmax + wMmax) + (cm + rest))))
          = eBaseDefaultVMul wEmax wMmax (cm + rest)
      unfold eBaseDefaultVMul; omega)
    (by unfold totalTC eBaseDefaultVMul; omega)         -- hstc

#verify_clean ehMul_from_zero_prepScratch_success_concrete

/-! ### DELIVERABLE 3 — the `EHNoWrap` limitation note (theorem-shaped, honest).

  `EHNoWrap S := 2^(S.ℓ + S.m) + 2^S.ℓ · S.d ≤ S.r` is an **analytic ORDER-SIZE assumption**: a lower
  bound on the multiplicative order `r` of `g` mod `N`.  It is NOT a circuit-semantics gap and NOT
  derivable from the generic `EHWeldSetting` — indeed it is provably FALSE for the old `ℓ = m` RSA
  specialization, as witnessed theorem-shaped by

    `EkeraHastadFaithfulOracleWeld.ge2021_rsa_no_wrap_incompatible`

  (`¬ (2^(ℓ+m) + 2^ℓ·d ≤ r)` whenever `ℓ = m`, `d = a+b`, `N = (2a+1)(2b+1)`, `r ≤ N−1`).  GE2021 makes
  `EHNoWrap` SATISFIABLE by using `ℓ = m − 20` (see `GE2021Params`); it is the paper-faithful order-size
  regime, not an artefact.

  Once `EHNoWrap S` holds, the `≥ 1/8` core genuinely follows from it ALONE: the analytic reindexing
  domination `EHNoWrapReindex.GroupDominatesEhProb_of_noWrap` is proven kernel-clean, so the wrapper's
  bound is honestly reduced to (a) the mechanical `EHMulConcreteSideConditions` bundle and (b) this single
  analytic assumption.  What remains OPEN is DISCHARGING `EHNoWrap`/the order size for concrete RSA
  instances — a number-theoretic fact about the order `r`, not a circuit obligation. -/
#check @FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld.ge2021_rsa_no_wrap_incompatible
#check @FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex.GroupDominatesEhProb_of_noWrap

end FormalRV.Audit.GidneyEkera2021.EHMulConcreteCapstone
