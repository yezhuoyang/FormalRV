/-
  FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys — the PHYSICAL from-|0…0⟩ same-object capstone.

  Upgrade of `ge2021_realCircuit_multiRun_separating_end_to_end_uncond` from "core-dim over the init STATE"
  (`ehTwoBaseAtMulInitState`) to the LITERAL PHYSICAL from-|0…0⟩ circuit: the initialization GATE
  `ehTwoBaseAtMulInitGateWithScratch` (with the `2·(cm+rest)` prep scratch) followed by the whole pipeline
  lifted over that scratch (`map_qubits`-lifted oracle ; bit-reversal ; QFT), applied to `basis0 fullDim`.

  The weld is the ALREADY-PROVEN scratch-strip `fromZero_marginal_eq_wireLayout_core` (Round 9): for the joint
  control index `pairIdx x`, the physical circuit's Born marginal EQUALS the core marginal over
  `ehTwoBaseAtMulInitState`, which (`phiCoreReal_ehInput_eq_initState`) equals `Pjoint x` = `Preg`'s good value.
  So `P_phys = Preg` pointwise, and the separating capstone transports verbatim.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.  Same remaining hypotheses as the
  `_uncond` headline (EHNoWrap + hregime + mechanical schedule/budget + `hcm` + RSA factors), re-expressed at the
  concrete windowing schedule `bits := cm + rest`, `wX = widthsOf (ℓ+m)`, `wY = widthsOf ℓ`.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealCircuitUncond
import FormalRV.Audit.GidneyEkera2021.Deviation.Resource.EHResourceRealMarginal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys

open FormalRV.Framework (uc_eval BaseUCom)
open FormalRV.SQIRPort (prob_partial_meas basis_vector map_qubits)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths widthsOf numWindows prefixW_widthsOf)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (ehTwoBaseWindowedInPlaceReducedFoldAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (cFlatV)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (ehTwoBaseAtMulInitState)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
  (ehTwoBaseAtMulInitGateWithScratch liftPermLowFix)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (EHWeldSetting EHNoWrap)
open FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld (composedGoodMeasProb)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitCapstone
  (Preg Pjoint pairIdx phiCoreReal phiCoreReal_ehInput_eq_initState)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitUncond
  (ge2021_realCircuit_multiRun_separating_end_to_end_uncond)
open FormalRV.Audit.GidneyEkera2021.EHResourceRealMarginal (fromZero_marginal_eq_wireLayout_core)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair)
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Shor.EkeraHastad.EHMultiRunSeparating (sepGoodTuples ehMultiRecover)

/-- The LITERAL from-|0…0⟩ physical circuit's Born probability at a good outcome `x` (canonical partner joint
    control `pairIdx x`): the initialization GATE `ehTwoBaseAtMulInitGateWithScratch` + the `map_qubits`-lifted
    pipeline over the `2·(cm+rest)` prep scratch, applied to `basis0 fullDim`, measured on the control register. -/
noncomputable def P_phys (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv : Nat) (hb1 : 1 ≤ cm + rest) (hN : 0 < S.N) (h1N : 1 < S.N)
    (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (x : Fin (2 ^ (S.ℓ + S.m))) : ℝ :=
  if hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d then
    prob_partial_meas
      (basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) (pairIdx S wX wY nX nY hA hB (x : ℕ) hx).val)
      (uc_eval (map_qubits (fun q => q)
            (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax (cm + rest)))
          : BaseUCom (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
              + 2 * (cm + rest)))
        * (uc_eval (map_qubits (fun q => q)
              (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                (eBaseDefaultVMul wEmax wMmax (cm + rest)))
            : BaseUCom (((prefixW wX nX + prefixW wY nY) + eBaseDefaultVMul wEmax wMmax (cm + rest))
                + 2 * (cm + rest)))
            * colReindex
                (congrArg (· + 2 * (cm + rest))
                  (adapterDim_eqVMul wEmax wMmax (cm + rest) wY wX nX nY).symm)
                (permState
                  (liftPermLowFix
                    (cosetBandSwapVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                    (2 * (cm + rest)))
                  (uc_eval (map_qubits (fun q => q)
                        (FormalRV.BQAlgo.Gate.toUCom
                          (expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
                          (ehTwoBaseWindowedInPlaceReducedFoldAtMul wEmax wMmax (cm + rest) S.N
                            wY wX nX nY S.g ginv S.y_inv y_inv_inv)))
                    * (uc_eval (ehTwoBaseAtMulInitGateWithScratch wEmax wMmax cm rest S.N restDim
                          wY wX nX nY hb1 hN h1N hbudget2 hstc)
                        * basis0 ((eBaseDefaultVMul wEmax wMmax (cm + rest)
                              + (prefixW wY nY + prefixW wX nX)) + 2 * (cm + rest)))))))
  else 0

/-- **The physical circuit's Born prob EQUALS `Preg`** (pointwise).  Weld the scratch-strip
    `fromZero_marginal_eq_wireLayout_core` (physical marginal = core marginal over `ehTwoBaseAtMulInitState`)
    with `phiCoreReal_ehInput_eq_initState` (that core = `phiCoreReal (ehInput)` = `Pjoint`'s state). -/
theorem P_phys_eq_Preg (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY ginv y_inv_inv : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hcmpos : 0 < cm) (hN : 0 < S.N) (h1N : 1 < S.N)
    (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ) :
    P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hN h1N hbudget2 hstc hA hB
      = Preg S wEmax wMmax (cm + rest) wY wX nX nY ginv y_inv_inv cm hA hB := by
  funext x
  unfold P_phys Preg
  by_cases hx : (x : ℕ) ∈ goodOutcomes S.ℓ S.m S.d
  · rw [dif_pos hx, dif_pos hx]
    unfold Pjoint
    rw [phiCoreReal_ehInput_eq_initState S wEmax wMmax (cm + rest) wY wX nX nY S.g ginv S.y_inv y_inv_inv cm
        hA hB]
    exact (fromZero_marginal_eq_wireLayout_core S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv
      hwEmax hwMmax hwEM hb1 hgg hyi hwX hwY hnXeq hnYeq hcmpos hN h1N hbudget2 hdim hstc
      (pairIdx S wX wY nX nY hA hB (x : ℕ) hx)).symm
  · rw [dif_neg hx, dif_neg hx]

/-- **★★★ THE PHYSICAL from-|0…0⟩ SAME-OBJECT SEPARATING CAPSTONE.**  `P := P_phys` is the Born probability of
    the LITERAL physical circuit `uc_eval (ehTwoBaseAtMulInitGateWithScratch ; lifted oracle ; bit-rev ; QFT) ·
    basis0 fullDim` — the init GATE from |0…0⟩ WITH the `2·(cm+rest)` prep scratch.  SAME conclusion as
    `_uncond` (positive separating mass ∧ real multi-run recovery of `d` ∧ RSA factor extraction), with
    `hdevL1`/`hdev`/Born facts all DISCHARGED.  Remaining hypotheses: `EHNoWrap` (sole number-theoretic gap) +
    `hregime` + mechanical schedule/budget (`bits := cm+rest`, `wX = widthsOf (ℓ+m)`, `wY = widthsOf ℓ`) +
    `hcm` (coset-pad √-threshold) + RSA factor structure. -/
theorem ge2021_realCircuit_multiRun_separating_end_to_end_phys
    (S : EHWeldSetting) (wEmax wMmax cm rest restDim : Nat) (wY wX : ℕ → ℕ)
    (nX nY w numWin ginv y_inv_inv s : Nat)
    (hwEmax : 0 < wEmax) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ cm + rest)
    (hnw0 : 0 < mulNumWin (cm + rest) wMmax) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + mulNumWin (cm + rest) wMmax * S.N ≤ 2 ^ (cm + rest))
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxVMul wEmax wMmax (cm + rest) (prefixW wY nY + prefixW wX nX))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ (cm + rest))
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax)
    (hcmpos : 0 < cm) (hN : 0 < S.N) (hbudget2 : 2 ^ cm * S.N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hstc : totalTC (cm + rest) restDim = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest))
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax (cm + rest) = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hmass : (∑ e ∈ Finset.range (2 ^ (prefixW wY nY + prefixW wX nX)),
        Complex.normSq (cFlatV wY nY (ehInput S.ℓ S.m) e)) ≤ 1)
    (hnw : EHNoWrap S) (hs : 1 ≤ s) (hregime : S.m + 2 * s + 2 ≤ s * S.ℓ)
    (hcm : (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm)))
          < (((1 / 2 : ℝ) * (1 / 8) ^ s) / ((s : ℝ) * (4 * (nY + nX)))) ^ 2)
    (a b' : ℕ) (hab : b' ≤ a) (hd : S.d = a + b') (hNfac : S.N = (2 * a + 1) * (2 * b' + 1)) :
    let P := P_phys S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hb1 hN S.h_N hbudget2 hstc hA hB
    let dev := 4 * ((↑(nY + nX)) * Real.sqrt (4 * ((∑ xx ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ yy ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (ehInput S.ℓ S.m xx yy))
            * (2 * (mulNumWin (cm + rest) wMmax : ℝ) / 2 ^ cm))))
    ((1 / 2 : ℝ) * (1 / 8) ^ s - (s : ℝ) * dev ≤ ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (0 < ∑ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∏ i, P (J i))
      ∧ (∀ J ∈ sepGoodTuples S.m S.ℓ s S.d, ∀ K : Fin s → ℕ,
          (∀ i, EHGoodPair S.m S.ℓ S.d (J i : ℕ) (K i)) →
            ehMultiRecover S.m S.ℓ s (fun i => (J i : ℕ)) K = S.d)
      ∧ ((S.d + 1) + ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * a + 1
          ∧ (S.d + 1) - ((S.d + 1) * (S.d + 1) - S.N).sqrt = 2 * b' + 1) := by
  intro P dev
  have hPeq : P = Preg S wEmax wMmax (cm + rest) wY wX nX nY ginv y_inv_inv cm hA hB :=
    P_phys_eq_Preg S wEmax wMmax cm rest restDim wY wX nX nY ginv y_inv_inv hwEmax hwMmax hwEM hb1 hgg hyi
      hwX hwY hnXeq hnYeq hcmpos hN S.h_N hbudget2 hdim hstc hA hB
  rw [hPeq]
  exact ge2021_realCircuit_multiRun_separating_end_to_end_uncond S wEmax wMmax (cm + rest) wY wX nX nY cm w
    numWin ginv y_inv_inv s hwMmax hwEM hb1 hnw0 hnX hgg hyi hwC hbudget hle hfit0 hfitAll hfitT hA hB ht
    hw hbits hN2 hmass hnw hs hregime hcm a b' hab hd hNfac

/-- **NON-VACUITY (scoped) — the coset-pad √-threshold `hcm` IS satisfiable at GE2021-scale constants.**
    At `nY+nX = 607` (RSA-2048 windowing: numWindows(ℓ)+numWindows(ℓ+m)), `mulNumWin = 422`, `s = 2`, the
    normalized EH input (`mass = 1`) and `cm = 51`, the exact `hcm` inequality of the capstone holds — so the
    numeric pad hypothesis is NOT vacuously unsatisfiable; a real `cm` clears it (+~7 bits over GE2021's ≈43.6,
    the honest loose-√ cost).  SCOPE: this witnesses the numeric `hcm` shape (with `mass = 1`) only.  `EHNoWrap`
    is CARRIED as the analytic order-size assumption and is NOT part of this witness (it is an order lower bound
    `2^(ℓ+m)+2^ℓ·d ≤ r`, not computably dischargeable at ℓ≈1003); the structural/mechanical hypotheses'
    joint satisfiability at these params was established by adversarial audit (a concrete Lean instance), not
    reproduced here as a single `#verify_clean` term. -/
theorem hcm_satisfiable_witness :
    (4 * ((1 : ℝ) * (2 * (422 : ℝ) / 2 ^ 51)))
      < (((1 / 2 : ℝ) * (1 / 8) ^ 2) / ((2 : ℝ) * (4 * (607 : ℝ)))) ^ 2 := by norm_num

#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys.P_phys_eq_Preg
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys.ge2021_realCircuit_multiRun_separating_end_to_end_phys
#verify_clean FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys.hcm_satisfiable_witness

end FormalRV.Audit.GidneyEkera2021.EHResourceRealCircuitPhys
