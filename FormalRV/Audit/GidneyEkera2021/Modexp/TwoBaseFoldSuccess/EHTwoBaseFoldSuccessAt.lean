/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt — Round 70 Deliverable F: the PARTIAL-WINDOW physical
  `≥ 1/8 − error` success capstone.  The variable-width (`At`) analogue of
  `EHTwoBaseFoldSuccess.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_of_noWrap_exactWidth`, and — the
  point of the whole partial-window arc — its instantiation with `widthsOf`, which makes the register widths
  `prefixW (widthsOf (ℓ+m) wEmax) nX = ℓ+m` and `prefixW (widthsOf ℓ wEmax) nY = ℓ` hold EXACTLY (`prefixW_widthsOf`)
  with NO `wE ∣ (ℓ+m)` / `wE ∣ ℓ` divisibility assumption.

  Chains Round-70 `adapter_post_qft_group_fibre_good_transferAt` (E: physical ≥ group-fibre − error) with the
  generic-width good-set bridge `adapter_goodPair_group_fibre_sum_eqAt`, the EH `≥ 1/8`
  (`eh_group_fibre_good_sum_ge_eighth_of_noWrap`), and the `ehInput` normalization.

  Kernel-clean; no `sorry`/`native_decide`/new axioms.  Resource counting remains forbidden.  Coherent ideal
  QFT scope only (NOT the paper's semi-classical/recycled QFT).  `numWin * wM = bits` remains the
  multiplication-window exactness assumption.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapterWeldAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldSuccess
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt

open FormalRV.BQAlgo
open FormalRV.Framework (uc_eval kron_vec_combine kron_vec_high kron_vec_low kron_vec_high_combine
  kron_vec_low_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl liftedTwoRegQFT)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting EHNoWrap groupFibreSum groupGoodMeasProb kPair_lt_of_mem_goodOutcomes mem_goodOutcomes_lt
   ehModexpGroupTarget)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths mixedScheduleV widthsOf numWindows prefixW_widthsOf widthsOf_pos_le)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt (expTopIdxV eBaseDefaultV cosetBandSwapV)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt
  (ehTwoBaseWindowedInPlaceReducedFoldAt foldIdealStateAt cFlatV)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter (flatControlBitReverse)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt (adapterDim_eqV)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterWeldAt (adapter_post_qft_group_fibre_good_transferAt)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess
  (goodPairControls ehInput_normSq_sum_eq_one eh_group_fibre_good_sum_ge_eighth_of_noWrap groupFibre_width_bridge)

/-- **★★★ Deliverable F support — the good-set group-fibre bridge at GENERIC control widths `(a, b, t)`.**  The
    variable-width analogue of `adapter_goodPair_group_fibre_sum_eq`: the group-fibre sum over the EH good control
    set equals the EH ledger's summed good probability, for ANY widths agreeing with `(ℓ+m, ℓ, bits)` (`hA`/`hB`/
    `ht`).  Verbatim port (fixed `nE1·wE`/`nE2·wE`/`eBaseDefault` → generic `a`/`b`/`t`). -/
theorem adapter_goodPair_group_fibre_sum_eqAt (S : EHWeldSetting) (a b t : Nat)
    (hA : a = S.ℓ + S.m) (hB : b = S.ℓ) (ht : t = S.bits) :
    (∑ x ∈ goodPairControls S a b,
        ∑ I : Fin (2 ^ t), Complex.normSq
          (fiberCtrl a b t (ehInput S.ℓ S.m)
            (fun p q => ehModexpGroupTarget S.g S.y_inv S.N p q) I
            (kron_vec_combine (⟨x.val / 2 ^ b, by
                refine Nat.div_lt_of_lt_mul ?_
                calc x.val < 2 ^ (a + b) := x.isLt
                  _ = 2 ^ b * 2 ^ a := by rw [pow_add, Nat.mul_comm]⟩ : Fin (2 ^ a))
              (⟨x.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b))) 0))
      = ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j := by
  unfold goodPairControls
  rw [Finset.sum_image (by
    intro p hp q hq hpq
    have hpl : p < 2 ^ a := by rw [hA]; exact mem_goodOutcomes_lt S.ℓ S.m S.d p hp
    have hql : q < 2 ^ a := by rw [hA]; exact mem_goodOutcomes_lt S.ℓ S.m S.d q hq
    have := congrArg Fin.val (congrArg kron_vec_high hpq)
    rw [kron_vec_high_combine, kron_vec_high_combine] at this
    simpa [Nat.mod_eq_of_lt hpl, Nat.mod_eq_of_lt hql] using this)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjl : j < 2 ^ a := by rw [hA]; exact mem_goodOutcomes_lt S.ℓ S.m S.d j hj
  have hkl : kPair S.ℓ S.m S.d j < 2 ^ b := by
    rw [hB]; exact kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj
  have hhi : (kron_vec_combine (⟨j % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ a))
        (⟨kPair S.ℓ S.m S.d j % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b))).val
        / 2 ^ b = j := by
    have := congrArg Fin.val (kron_vec_high_combine
      (⟨j % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ a))
      (⟨kPair S.ℓ S.m S.d j % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b)))
    simpa [kron_vec_high, Nat.mod_eq_of_lt hjl] using this
  have hlo : (kron_vec_combine (⟨j % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ a))
        (⟨kPair S.ℓ S.m S.d j % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b))).val
        % 2 ^ b = kPair S.ℓ S.m S.d j := by
    have := congrArg Fin.val (kron_vec_low_combine
      (⟨j % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ a))
      (⟨kPair S.ℓ S.m S.d j % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b)))
    simpa [kron_vec_low, Nat.mod_eq_of_lt hkl] using this
  rw [groupGoodMeasProb, dif_pos hj, groupFibreSum]
  rw [groupFibre_width_bridge a b t (ehInput S.ℓ S.m)
      (fun p q => ehModexpGroupTarget S.g S.y_inv S.N p q)
      (kron_vec_combine (⟨_, hjl⟩ : Fin (2 ^ a)) (⟨_, hkl⟩ : Fin (2 ^ b)))
      (S.ℓ + S.m) S.ℓ S.bits hA.symm hB.symm ht.symm
      (kron_vec_combine (⟨j, mem_goodOutcomes_lt S.ℓ S.m S.d j hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
        (⟨kPair S.ℓ S.m S.d j, kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj⟩ : Fin (2 ^ S.ℓ)))
      (by
        show (j : ℕ) * 2 ^ S.ℓ + kPair S.ℓ S.m S.d j = j * 2 ^ b + kPair S.ℓ S.m S.d j
        rw [hB])]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  congr 2
  apply Fin.ext
  show (kron_vec_combine (⟨j % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ a))
        (⟨kPair S.ℓ S.m S.d j % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b))).val
        / 2 ^ b * 2 ^ b
      + (kron_vec_combine (⟨j % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ a))
        (⟨kPair S.ℓ S.m S.d j % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b))).val
        % 2 ^ b
      = j * 2 ^ b + kPair S.ℓ S.m S.d j
  rw [hhi, hlo]

/-- **★★★ Deliverable F (exact-width) — the physical `≥ 1/8 − error` capstone on the LITERAL partial-window folded
    oracle** (At layer, carrying the width equalities `hA`/`hB`/`ht`).  For the EH uniform input `ehInput S.ℓ S.m`,
    the physical good-outcome probability over the EH good control set is `≥ 1/8 − 2·(nY+nX)·√(4·(2·numWin/2^cm))`
    under `EHNoWrap S`.  Chains Round-70 `adapter_post_qft_group_fibre_good_transferAt` (E) with the good-set bridge,
    the EH `≥ 1/8`, and the `ehInput` normalization. -/
theorem adapter_post_qft_physical_good_prob_ge_eighth_minus_error_exactWidthAt
    (S : EHWeldSetting) (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm ginv y_inv_inv : Nat)
    (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hnw : 0 < numWin) (hnX : 0 < nX)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + numWin * S.N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultV wEmax wM bits numWin)
    (hA : prefixW wX nX = S.ℓ + S.m) (hB : prefixW wY nY = S.ℓ)
    (ht : eBaseDefaultV wEmax wM bits numWin = S.bits) (hnw' : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑(nY + nX)) * Real.sqrt (4 * (1 * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S (prefixW wX nX) (prefixW wY nY),
          prob_partial_meas
            (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
            (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
              * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                    (eBaseDefaultV wEmax wM bits numWin))
                  * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                      (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                        (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                            (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits S.N numWin wY wX nX nY S.g ginv
                              S.y_inv y_inv_inv))
                          * foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) S.N cm
                              (concatWidths wY wX nY) (mixedScheduleV S.g S.y_inv (concatWidths wY wX nY) nY)
                              (cFlatV wY nY (ehInput S.ℓ S.m)) 0)))) := by
  have hN1 : 1 < S.N := S.h_N
  have hN0 : 0 < S.N := by omega
  have hcnorm : (∑ x ∈ Finset.range (2 ^ prefixW wX nX), ∑ y ∈ Finset.range (2 ^ prefixW wY nY),
      Complex.normSq (ehInput S.ℓ S.m x y)) = 1 := by
    rw [hA, hB]; exact ehInput_normSq_sum_eq_one S.ℓ S.m
  have hAt := adapter_post_qft_group_fibre_good_transferAt wEmax wM bits S.N numWin wY wX nX nY S.g ginv
    S.y_inv y_inv_inv cm (ehInput S.ℓ S.m) hwM hwEM hb1 hbits hN0 hnw hN1 hnX hgg hyi hwC hbudget hle
    hLX hLY hfit0 hfitAll hfitT (le_of_eq hcnorm) (goodPairControls S (prefixW wX nX) (prefixW wY nY))
  rw [adapter_goodPair_group_fibre_sum_eqAt S (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin) hA hB ht, hcnorm] at hAt
  linarith [hAt, eh_group_fibre_good_sum_ge_eighth_of_noWrap S hnw']

/-- **★★★ Deliverable F — the FULLY PARTIAL-WINDOW physical `≥ 1/8 − error` capstone.**  Choosing the exponent
    schedules `wX := widthsOf (ℓ+m) wEmax`, `wY := widthsOf ℓ wEmax` (with `nX/nY := numWindows …`) makes the
    register widths hold EXACTLY (`prefixW (widthsOf (ℓ+m) wEmax) (numWindows (ℓ+m) wEmax) = ℓ+m`, by
    `prefixW_widthsOf`) — with NO `wEmax ∣ (ℓ+m)` divisibility.  So the width equalities `hA`/`hB`, the positivity
    `hLX`/`hLY`, the per-window contract `hwC` (`widthsOf_pos_le`), and the register-fit `hle` are all DISCHARGED,
    and the physical good-outcome probability on the LITERAL partial-window folded oracle is `≥ 1/8 −
    2·(nY+nX)·√(4·(2·numWin/2^cm))` under `EHNoWrap S`.  The concrete GE2021 (`ℓ = m−20`, `n_e = m+2ℓ`) success
    path with no window-divisibility assumption — coherent-QFT scope, no resource counting. -/
theorem adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindow
    (S : EHWeldSetting) (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY cm ginv y_inv_inv : Nat)
    (hwEmax : 0 < wEmax) (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hnw : 0 < numWin)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + numWin * S.N ≤ 2 ^ bits)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultV wEmax wM bits numWin)
    (ht : eBaseDefaultV wEmax wM bits numWin = S.bits) (hnw' : EHNoWrap S)
    (hwX : wX = widthsOf (S.ℓ + S.m) wEmax) (hwY : wY = widthsOf S.ℓ wEmax)
    (hnXeq : nX = numWindows (S.ℓ + S.m) wEmax) (hnYeq : nY = numWindows S.ℓ wEmax) :
    (1 / 8 : ℝ) - 2 * (↑(nY + nX)) * Real.sqrt (4 * (1 * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S (prefixW wX nX) (prefixW wY nY),
          prob_partial_meas
            (FormalRV.SQIRPort.basis_vector (2 ^ (prefixW wX nX + prefixW wY nY)) x.val)
            (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
              * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
                    (eBaseDefaultV wEmax wM bits numWin))
                  * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                      (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                        (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                            (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits S.N numWin wY wX nX nY S.g ginv
                              S.y_inv y_inv_inv))
                          * foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) S.N cm
                              (concatWidths wY wX nY) (mixedScheduleV S.g S.y_inv (concatWidths wY wX nY) nY)
                              (cFlatV wY nY (ehInput S.ℓ S.m)) 0)))) := by
  have hA : prefixW wX nX = S.ℓ + S.m := by
    rw [hwX, hnXeq]; exact prefixW_widthsOf (S.ℓ + S.m) wEmax hwEmax
  have hB : prefixW wY nY = S.ℓ := by rw [hwY, hnYeq]; exact prefixW_widthsOf S.ℓ wEmax hwEmax
  have hLX : 0 < prefixW wX nX := by rw [hA]; have := S.h_ℓ; omega
  have hLY : 0 < prefixW wY nY := by rw [hB]; exact S.h_ℓ
  have hnX : 0 < nX := by
    have hLpos : 0 < S.ℓ + S.m := by have := S.h_ℓ; omega
    rw [hnXeq]
    unfold numWindows
    by_cases h : (S.ℓ + S.m) % wEmax = 0
    · rw [if_pos h, Nat.add_zero]
      exact (Nat.one_le_div_iff hwEmax).mpr (Nat.le_of_dvd hLpos (Nat.dvd_of_mod_eq_zero h))
    · rw [if_neg h]
      exact Nat.add_pos_right _ Nat.one_pos
  have hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax := by
    intro k hk
    unfold concatWidths
    by_cases hkn : k < nY
    · rw [if_pos hkn, hwY]
      exact (widthsOf_pos_le S.ℓ wEmax hwEmax k (hnYeq ▸ hkn)).2
    · rw [if_neg hkn, hwX]
      have hkx : k - nY < numWindows (S.ℓ + S.m) wEmax := by rw [← hnXeq]; omega
      exact (widthsOf_pos_le (S.ℓ + S.m) wEmax hwEmax (k - nY) hkx).2
  have hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) := by
    show prefixW wY nY + prefixW wX nX
      ≤ eBaseDefaultV wEmax wM bits numWin + (prefixW wY nY + prefixW wX nX)
    exact Nat.le_add_left _ _
  exact adapter_post_qft_physical_good_prob_ge_eighth_minus_error_exactWidthAt S wEmax wM bits numWin
    wY wX nX nY cm ginv y_inv_inv hwM hwEM hb1 hbits hnw hnX hgg hyi hwC hbudget hle hLX hLY hfit0 hfitAll
    hfitT hA hB ht hnw'

/-- **★★★ Round 71 Deliverable 0 — the PUBLIC canonical partial-window capstone.**  The Round-70 partial-window
    theorem with the exponent-window schedules FIXED to the canonical `widthsOf` choice internally, so the four
    definitional width-equality hypotheses (`hwX`/`hwY`/`hnXeq`/`hnYeq`) are discharged (`rfl`) and no longer
    exposed to the caller.  The multiplication-window exactness assumption `numWin * wM = bits` (`hbits`) is kept
    EXPLICIT — it is the next paper-mismatch blocker (Round 71 Deliverables A–D address it). -/
theorem adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindow_canonical
    (S : EHWeldSetting) (wEmax wM bits numWin cm ginv y_inv_inv : Nat)
    (hwEmax : 0 < wEmax) (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits)
    (hbits : numWin * wM = bits) (hnw : 0 < numWin)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + numWin * S.N ≤ 2 ^ bits)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefaultV wEmax wM bits numWin)
    (ht : eBaseDefaultV wEmax wM bits numWin = S.bits) (hnw' : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑(numWindows S.ℓ wEmax + numWindows (S.ℓ + S.m) wEmax))
        * Real.sqrt (4 * (1 * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)),
          prob_partial_meas
            (FormalRV.SQIRPort.basis_vector
              (2 ^ (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                + prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax))) x.val)
            (uc_eval (liftedTwoRegQFT (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)) (eBaseDefaultV wEmax wM bits numWin))
              * (uc_eval (flatControlBitReverse
                    (prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax))
                    (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)) (eBaseDefaultV wEmax wM bits numWin))
                  * colReindex (adapterDim_eqV wEmax wM bits numWin (widthsOf S.ℓ wEmax)
                        (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
                        (numWindows S.ℓ wEmax)).symm
                      (permState (cosetBandSwapV wEmax wM bits numWin
                          (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                            + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                        (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin
                              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)))
                            (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits S.N numWin
                              (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                              (numWindows (S.ℓ + S.m) wEmax) (numWindows S.ℓ wEmax) S.g ginv S.y_inv y_inv_inv))
                          * foldIdealStateAt wEmax wM bits numWin
                              (prefixW (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax)
                                + prefixW (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)) S.N cm
                              (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                                (numWindows S.ℓ wEmax))
                              (mixedScheduleV S.g S.y_inv
                                (concatWidths (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax)
                                  (numWindows S.ℓ wEmax)) (numWindows S.ℓ wEmax))
                              (cFlatV (widthsOf S.ℓ wEmax) (numWindows S.ℓ wEmax) (ehInput S.ℓ S.m)) 0)))) :=
  adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindow S wEmax wM bits numWin
    (widthsOf S.ℓ wEmax) (widthsOf (S.ℓ + S.m) wEmax) (numWindows (S.ℓ + S.m) wEmax)
    (numWindows S.ℓ wEmax) cm ginv y_inv_inv hwEmax hwM hwEM hb1 hbits hnw hgg hyi hbudget hfit0 hfitAll
    hfitT ht hnw' rfl rfl rfl rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt.adapter_goodPair_group_fibre_sum_eqAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_exactWidthAt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindow
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_partialWindow_canonical

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccessAt
