/-
  FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitUncond — STRENGTHENING of the same-object resource
  separating capstone: DISCHARGE the carried Born-normalization hypotheses `hP1`, `hQ0`, `hQ1`.

  `EHResourceRealCircuitCapstone.ge2021_realCircuit_multiRun_separating_end_to_end` closes `hdevL1` and
  declares same-object (P = the REAL `ehTwoBaseWindowedInPlaceReducedFoldAtMul` circuit's Born prob), but
  carries the three standard "marginal-mass ≤ 1 / ≥ 0" facts `hP1`/`hQ0`/`hQ1` as hypotheses.  This file
  PROVES them: `Preg` and (via lemma B at the pair index) `composedGoodMeasProb` are both the
  `goodMarginal` (`EHResourceReindex`) of a normalized state, whose good-pair marginals are the Born
  probabilities of DISTINCT joint control indices `x ↦ x·2^(prefixW wY) + kPair x` (injective), so their sum
  is a sub-sum of the total `= pmNorm² ≤ 1` (`sum_goodMarginal_le_one`).

  Result `ge2021_realCircuit_multiRun_separating_end_to_end_uncond`: the SAME same-object separating capstone
  with `hP1`/`hQ0`/`hQ1` REMOVED — remaining hypotheses are EHNoWrap + hregime + mechanical setup + the
  numeric pad threshold `hcm` + the RSA factor structure ONLY.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitCapstone
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceReindex
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitUncond

open FormalRV.SQIRPort (prob_partial_meas prob_partial_meas_nonneg)
open FormalRV.Shor.Approx (pmNorm)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW concatWidths)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)
open FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld (composedGoodMeasProb)
open FormalRV.Audit.GidneyEkera2021.EHResourceReindex (goodMarginal sum_goodMarginal_le_one)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone
  (Preg Pjoint Qjoint phiCoreReal psiCoreIdeal pairIdx pmNorm_phiCoreReal_le pmNorm_psiCoreIdeal_le
   Qjoint_pairIdx_eq_composedGoodMeasProb ge2021_realCircuit_multiRun_separating_end_to_end)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair)

/-- `Preg` (REAL circuit first-register prob) IS the `goodMarginal` of the real core state `phiCoreReal`
    (`c := ehInput`).  Defeq: `Pjoint(pairIdx x) = prob (basis (x·2^(prefixW wY) + kPair x)) phiCoreReal`. -/
theorem Preg_eq_goodMarginal (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv cm : Nat) (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) :
    Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x
      = goodMarginal S (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)
          (phiCoreReal wEmax wMmax bits S.N wY wX nX nY S.g ginv S.y_inv y_inv_inv cm (ehInput S.ℓ S.m)) x := by
  unfold Preg goodMarginal
  by_cases hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d
  · rw [dif_pos hx, if_pos hx]; unfold Pjoint pairIdx; rfl
  · rw [dif_neg hx, if_neg hx]

/-- `composedGoodMeasProb` IS the `goodMarginal` of the ideal core state `psiCoreIdeal` (`c := ehInput`).
    Good branch = lemma B at the pair index; off-good both sides `0`. -/
theorem composed_eq_goodMarginal (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm w numWin ginv y_inv_inv : Nat)
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax bits = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (x : Fin (2 ^ (S.ℓ + S.m))) :
    composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ)
      = goodMarginal S (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)
          (psiCoreIdeal wEmax wMmax bits S.N wY wX nX nY S.g S.y_inv cm (ehInput S.ℓ S.m)) x := by
  unfold goodMarginal
  by_cases hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d
  · rw [if_pos hx, ← Qjoint_pairIdx_eq_composedGoodMeasProb S wEmax wMmax bits wY wX nX nY cm w numWin
        ginv y_inv_inv hLX hLY hfit0 hfitAll hfitT hA hB ht hw hbits hN2 hg hyi (x : ℕ) hx]
    unfold Qjoint pairIdx; rfl
  · rw [if_neg hx, composedGoodMeasProb, dif_neg hx]

/-- **★★★ STRENGTHENED same-object resource separating capstone — `hP1`/`hQ0`/`hQ1` DISCHARGED.**  The REAL
    `ehTwoBaseWindowedInPlaceReducedFoldAtMul` resource circuit from the EH input: positive separating mass ∧
    real multi-run recovery of `d` ∧ RSA factor extraction, with `hdevL1` discharged, `hdev` discharged from
    the coset-pad threshold `hcm`, and the Born-normalization facts NOW PROVEN.  Remaining hypotheses:
    `EHNoWrap` (the sole number-theoretic gap) + `hregime` + mechanical schedule/budget + `hcm` + RSA factors. -/
theorem ge2021_realCircuit_multiRun_separating_end_to_end_uncond
    (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm w numWin ginv y_inv_inv s : Nat)
    (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hnw0 : 0 < mulNumWin bits wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin bits wMmax * S.N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax bits = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1)) :
    let P := Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm))))
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  have hN0 : 0 < S.N := by have := S.h_N; omega
  have hN1 : 1 < S.N := S.h_N
  have hLX : 0 < prefixW wX nX := by rw [hA]; have := S.h_ℓ; omega
  have hLY : 0 < prefixW wY nY := by rw [hB]; exact S.h_ℓ
  have hax : S.ℓ + S.m ≤ prefixW wX nX := le_of_eq hA.symm
  have hbx : S.ℓ ≤ prefixW wY nY := le_of_eq hB.symm
  -- hP1 : ∑ Preg ≤ 1  (Preg = goodMarginal phiCoreReal, sum ≤ pmNorm² ≤ 1)
  have hφ : pmNorm (phiCoreReal wEmax wMmax bits S.N wY wX nX nY S.g ginv S.y_inv y_inv_inv cm
      (ehInput S.ℓ S.m)) ≤ 1 :=
    pmNorm_phiCoreReal_le wEmax wMmax bits S.N wY wX nX nY S.g ginv S.y_inv y_inv_inv cm (ehInput S.ℓ S.m)
      hwMmax hwEM hb1 hN0 hN1 hbudget hwC hLX hLY hmass
  have hP1 : ∑ x, Preg S wEmax wMmax bits wY wX nX nY ginv y_inv_inv cm hA hB x ≤ 1 := by
    rw [Finset.sum_congr rfl (fun x _ => Preg_eq_goodMarginal S wEmax wMmax bits wY wX nX nY ginv
      y_inv_inv cm hA hB x)]
    exact sum_goodMarginal_le_one S (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)
      hax hbx _ hφ
  -- hQ0 : 0 ≤ composedGoodMeasProb
  have hQ0 : ∀ x : Fin (2 ^ (S.ℓ + S.m)), 0 ≤ composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ) := by
    intro x
    unfold composedGoodMeasProb
    split
    · exact prob_partial_meas_nonneg _ _
    · exact le_refl 0
  -- hQ1 : ∑ composedGoodMeasProb ≤ 1  (= goodMarginal psiCoreIdeal, sum ≤ pmNorm² ≤ 1)
  have hψ : pmNorm (psiCoreIdeal wEmax wMmax bits S.N wY wX nX nY S.g S.y_inv cm (ehInput S.ℓ S.m)) ≤ 1 :=
    pmNorm_psiCoreIdeal_le wEmax wMmax bits S.N wY wX nX nY S.g S.y_inv cm (ehInput S.ℓ S.m)
      hN0 hN1 hnX hbudget hLX hLY hmass
  have hQ1 : ∑ x : Fin (2 ^ (S.ℓ + S.m)), composedGoodMeasProb S w numWin ginv y_inv_inv (x : ℕ) ≤ 1 := by
    rw [Finset.sum_congr rfl (fun x _ => composed_eq_goodMarginal S wEmax wMmax bits wY wX nX nY cm w numWin
      ginv y_inv_inv hLX hLY hfit0 hfitAll hfitT hA hB ht hw hbits hN2 hgg hyi x)]
    exact sum_goodMarginal_le_one S (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits)
      hax hbx _ hψ
  exact ge2021_realCircuit_multiRun_separating_end_to_end S wEmax wMmax bits wY wX nX nY cm w numWin ginv
    y_inv_inv s hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle hfit0 hfitAll hfitT hA hB ht hw hbits hN2
    hmass hnw hs hregime hP1 hQ0 hQ1 hcm a b' hab hd hNfac

#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitUncond.Preg_eq_goodMarginal
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitUncond.composed_eq_goodMarginal
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitUncond.ge2021_realCircuit_multiRun_separating_end_to_end_uncond

end FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitUncond
