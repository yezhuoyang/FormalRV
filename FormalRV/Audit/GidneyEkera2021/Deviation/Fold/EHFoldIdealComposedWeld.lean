/-
  FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld — lemma (B): the good-control marginal of the
  FULL wrapped IDEAL state (liftedTwoRegQFT · flatControlBitReverse · colReindex · permState(cosetBandSwap) ·
  twoBaseFoldIdealTargetStateAtMul) EQUALS `composedGoodMeasProb` (the flat-ladder canonical-partner Born prob).

  This is the single named ideal-side marginal identity that welds the two-base folded (AtMul, resource-optimized)
  oracle's ideal endpoint to the flat-ladder success object.  It is assembled from three ALREADY-PROVEN links:

    • LINK 1  `adapter_ideal_qft_marginal_group_fibreAtMul` (EHMulSuccess) — the wrapped ideal marginal at a
              control `(j,k)` equals the `fiberCtrl` group-fibre sum (this ALREADY absorbs the coset-encoding
              plus all four wrapping layers: the two-register QFT, the bit-reversal adapter, the `colReindex`
              dimension cast, and the `permState (cosetBandSwapVMul)` permutation).
    • LINK 2  `groupFibre_width_bridge` (EHTwoBaseFoldSuccess) — the dimension/coefficient reconciliation that
              rewrites the group-fibre sum from the schedule widths `(prefixW wX nX, prefixW wY nY,
              eBaseDefaultVMul …)` into the canonical `(S.ℓ+S.m, S.ℓ, S.bits)` widths, given the schedule
              identities `hA`/`hB`/`ht`.
    • LINK 3  `ehComposedCircuit_control_marginal_eq_groupFibreSum` (EHComposedCircuitWeld) — the flat-ladder
              control marginal equals `groupFibreSum`, hence `composedGoodMeasProb` (good branch).

  Two theorems, both `#verify_clean` (axioms ⊆ {propext, Classical.choice, Quot.sound}); no `sorry`,
  no `native_decide`.  Coherent ideal-QFT scope only.

  This is STEP 1 (lemma (B)) of the same-object resource separating assembly.  STEP 2 (real-side identity:
  `uc_eval (real from-|0…0⟩ circuit) · |0…0⟩` = (A)'s real-side state) and STEP 3 (P-instantiation + `hdevL1`
  discharge + capstone) remain to be assembled on top of this in EHResourceSeparatingMass.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulSuccess
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EHComposedCircuitWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld

open FormalRV.BQAlgo
open FormalRV.Framework
open FormalRV.Framework (uc_eval basis_vector kron_vec_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT fiberCtrl)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting groupFibreSum groupGoodMeasProb ehModexpGroupTarget
   mem_goodOutcomes_lt kPair_lt_of_mem_goodOutcomes)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul cosetBandSwapVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase (twoBaseFoldIdealTargetStateAtMul)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess (groupFibre_width_bridge)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (adapterDim_eqVMul adapter_ideal_qft_marginal_group_fibreAtMul)
open FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld
  (composedGoodMeasProb ehComposedCircuit_control_marginal_eq_groupFibreSum)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair)

/-- **LINK 3 bridge** — for a good outcome `j`, the flat-ladder canonical-partner Born prob
    `composedGoodMeasProb` equals `groupFibreSum S j (kPair j)`. -/
theorem composedGoodMeasProb_eq_groupFibreSum
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : Nat)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (j : ℕ) (hj : j ∈ goodOutcomes S.ℓ S.m S.d) :
    composedGoodMeasProb S w numWin ginv y_inv_inv j
      = groupFibreSum S j (kPair S.ℓ S.m S.d j)
          (mem_goodOutcomes_lt S.ℓ S.m S.d j hj)
          (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj) := by
  unfold composedGoodMeasProb
  rw [dif_pos hj]
  exact ehComposedCircuit_control_marginal_eq_groupFibreSum S w numWin ginv y_inv_inv hw hbits hN2 hg hyi
    j (kPair S.ℓ S.m S.d j)
    (mem_goodOutcomes_lt S.ℓ S.m S.d j hj)
    (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj)

/-- **★★★ lemma (B)** — the good-control marginal of the FULL wrapped IDEAL state equals `composedGoodMeasProb`.
    For a good outcome `j` (canonical partner `k = kPair j`), under the schedule identities
    `hA : prefixW wX nX = S.ℓ + S.m`, `hB : prefixW wY nY = S.ℓ`, `ht : eBaseDefaultVMul … = S.bits`. -/
theorem foldIdeal_post_qft_marginal_eq_composedGoodMeasProb
    (S : EHWeldSetting) (wEmax wMmax bits : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm w numWin ginv y_inv_inv : Nat)
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultVMul wEmax wMmax bits)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultVMul wEmax wMmax bits = S.bits)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (j : ℕ) (hj : j ∈ goodOutcomes S.ℓ S.m S.d) :
    prob_partial_meas
        (basis_vector (2 ^ (prefixW wX nX + prefixW wY nY))
          (kron_vec_combine
            (⟨j, by rw [hA]; exact mem_goodOutcomes_lt S.ℓ S.m S.d j hj⟩ : Fin (2 ^ prefixW wX nX))
            (⟨kPair S.ℓ S.m S.d j, by rw [hB]; exact kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj⟩
              : Fin (2 ^ prefixW wY nY))).val)
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits))
              * colReindex (adapterDim_eqVMul wEmax wMmax bits wY wX nX nY).symm
                  (permState (cosetBandSwapVMul wEmax wMmax bits (prefixW wY nY + prefixW wX nX))
                    (twoBaseFoldIdealTargetStateAtMul wEmax wMmax bits wY wX nX nY S.N cm S.g S.y_inv
                      (ehInput S.ℓ S.m)))))
      = composedGoodMeasProb S w numWin ginv y_inv_inv j := by
  have hN0 : 0 < S.N := by have := S.h_N; omega
  have hjX : j < 2 ^ prefixW wX nX := by rw [hA]; exact mem_goodOutcomes_lt S.ℓ S.m S.d j hj
  have hkY : kPair S.ℓ S.m S.d j < 2 ^ prefixW wY nY := by
    rw [hB]; exact kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj
  rw [adapter_ideal_qft_marginal_group_fibreAtMul wEmax wMmax bits wY wX nX nY S.N cm S.g S.y_inv
        (ehInput S.ℓ S.m) hN0 hLX hLY hfit0 hfitAll hfitT j (kPair S.ℓ S.m S.d j) hjX hkY]
  rw [groupFibre_width_bridge (S.ℓ + S.m) S.ℓ S.bits (ehInput S.ℓ S.m)
        (fun x y => ehModexpGroupTarget S.g S.y_inv S.N x y)
        (kron_vec_combine (⟨j, mem_goodOutcomes_lt S.ℓ S.m S.d j hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
          (⟨kPair S.ℓ S.m S.d j, kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj⟩ : Fin (2 ^ S.ℓ)))
        (prefixW wX nX) (prefixW wY nY) (eBaseDefaultVMul wEmax wMmax bits) hA hB ht
        (kron_vec_combine (⟨j, hjX⟩ : Fin (2 ^ prefixW wX nX))
          (⟨kPair S.ℓ S.m S.d j, hkY⟩ : Fin (2 ^ prefixW wY nY)))
        (by
          show (j : ℕ) * 2 ^ prefixW wY nY + kPair S.ℓ S.m S.d j
              = (j : ℕ) * 2 ^ S.ℓ + kPair S.ℓ S.m S.d j
          rw [hB])]
  rw [composedGoodMeasProb_eq_groupFibreSum S w numWin ginv y_inv_inv hw hbits hN2 hg hyi j hj]
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld.composedGoodMeasProb_eq_groupFibreSum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld.foldIdeal_post_qft_marginal_eq_composedGoodMeasProb

end FormalRV.Audit.GidneyEkera2021.EHFoldIdealComposedWeld
