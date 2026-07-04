/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess — Round 46: specialize the Round-45 group-fibre good
  transfer toward the EH ≥ 1/8 success ledger.

  Round 45 (`adapter_post_qft_group_fibre_good_transfer`) proved: physical good probability of the LITERAL
  folded two-base oracle + real bit-reversal adapter + coherent QFT is `≥` the group-fibre good probability
  minus the Round-44 error, under the single coefficient normalization `∑ₓ∑ᵧ ‖c x y‖² ≤ 1`.

  This file supplies the EH-side ingredients: the EH uniform input `ehInput` is exactly L²-normalized
  (`ehInput_normSq_sum_eq_one`), so it satisfies the Round-45 `hcnorm` hypothesis; and the EH ≥ 1/8 per-run
  success `∑_{goodOutcomes} groupGoodMeasProb S ≥ 1/8` is available from `EHNoWrap` (GE2021's `ℓ = m − 20`)
  via the already-proven `GroupDominatesEhProb_of_noWrap`.

  HONEST SCOPE: coherent-QFT semantic correctness only.  No resource counting.  The remaining gap to a fully
  welded physical `≥ 1/8 − error` capstone is the WIDTH/dimT alignment between Round-45's fibre widths
  (`nE1·wE`, `nE2·wE`, `eBaseDefault`) and the EH setting's (`ℓ+m`, `ℓ`, `bits`) — a Fin-type dimension cast,
  documented theorem-shaped below.  Kernel-clean; no `sorry`/`native_decide`/new axioms.
-/
import FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter
import FormalRV.Audit.Gidney2025.EkeraHastadCircuit
import FormalRV.Audit.Gidney2025.EkeraEndToEnd
import FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex

namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess

open FormalRV.Audit.Gidney2025.EkeraHastadCircuit (ehInput)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl liftedTwoRegQFT)
open FormalRV.Framework
  (uc_eval kron_vec_combine kron_vec_high kron_vec_low kron_vec_high_combine kron_vec_low_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.Audit.Gidney2025.EkeraEndToEnd (goodOutcomes kPair)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting EHNoWrap groupGoodMeasProb groupFibreSum ehModexpGroupTarget mem_goodOutcomes_lt
   kPair_lt_of_mem_goodOutcomes faithfulEH_group_per_run_ge_eighth_of_domination)
open FormalRV.Audit.GidneyEkera2021.EHNoWrapReindex (GroupDominatesEhProb_of_noWrap)
open FormalRV.Shor.WindowedCircuit (eBaseDefault expTopIdx)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFold (ehTwoBaseWindowedInPlaceReducedFold mixedSchedule cFlat)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFold (foldIdealState)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (cosetBandSwap expBasis mulResidue)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
  (cosetBandStateTwo cosetBandStateTwoExpSuperR cosetBandStateTwo_eq_kron dataBandStateTwo
   dataBandStateTwo_e_indep)
open FormalRV.Framework (kron_vec kron_vec_apply kron_vec_smul_right basis_vector bitReverseVal
  bitReverseVal_lt bitReverseVal_involutive f_to_vec_lsb_testBit_eq_basis_bitReverse)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0 uc_eval_npar_H_basis0)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter
  (flatControlBitReverse adapterDim_eq adapter_post_qft_group_fibre_good_transfer)

/-- **★ The uniform two-register amplitude is L²-normalized.**  `∑_{x<2^A} ∑_{y<2^B} ‖1/√(2^(A+B))‖² =
    2^A·2^B·(1/2^(A+B)) = 1`.  The generic form behind `ehInput`'s normalization. -/
theorem uniform_coeff_normSq_sum (A B : Nat) :
    (∑ _x ∈ Finset.range (2 ^ A), ∑ _y ∈ Finset.range (2 ^ B),
        Complex.normSq ((1 / (Real.sqrt (2 ^ (A + B)) : ℂ)))) = 1 := by
  have hns : Complex.normSq ((1 / (Real.sqrt (2 ^ (A + B)) : ℂ))) = 1 / (2 : ℝ) ^ (A + B) := by
    rw [map_div₀, Complex.normSq_one, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
  simp only [hns, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_add]
  field_simp

/-- **★★ Round 46 — the EH uniform input satisfies the Round-45 normalization hypothesis.**  For the EH
    coefficient table `ehInput ℓ m` (uniform amplitude `1/√(2^(2ℓ+m))`), the two-register mass over the
    control ranges `[0,2^(ℓ+m)) × [0,2^ℓ)` is exactly `1`.  This is precisely `hcnorm` (with equality) for
    the specialization `c := ehInput ℓ m`, `nE1·wE = ℓ+m`, `nE2·wE = ℓ`. -/
theorem ehInput_normSq_sum_eq_one (ℓ m : Nat) :
    (∑ x ∈ Finset.range (2 ^ (ℓ + m)), ∑ y ∈ Finset.range (2 ^ ℓ),
        Complex.normSq (ehInput ℓ m x y)) = 1 := by
  have hexp : 2 * ℓ + m = (ℓ + m) + ℓ := by ring
  simp only [ehInput, hexp]
  exact uniform_coeff_normSq_sum (ℓ + m) ℓ

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.uniform_coeff_normSq_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.ehInput_normSq_sum_eq_one

/-- **★★ Round 46 — the EH group-fibre good probability meets `≥ 1/8` under `EHNoWrap`.**  Packages the
    paper-faithful GE2021 RSA success floor (`ℓ = m − 20` makes `EHNoWrap` satisfiable): the already-proven
    `GroupDominatesEhProb_of_noWrap` discharges `GroupDominatesEhProb`, and
    `faithfulEH_group_per_run_ge_eighth_of_domination` lifts it to the per-run `≥ 1/8` on the SUMMED
    group-fibre probability `∑_{goodOutcomes} groupGoodMeasProb`.  This is the group-fibre lower bound that
    the Round-45 physical transfer (`adapter_post_qft_group_fibre_good_transfer`) subtracts its error from —
    once the width/dimT alignment bridge (see ledger blocker) welds the two group-fibre sums. -/
theorem eh_group_fibre_good_sum_ge_eighth_of_noWrap (S : EHWeldSetting) (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j :=
  faithfulEH_group_per_run_ge_eighth_of_domination S (GroupDominatesEhProb_of_noWrap S hnw)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.eh_group_fibre_good_sum_ge_eighth_of_noWrap

/-- **★★ Round 46 — the group-fibre sum is invariant under the width/dimT ALIGNMENT.**  The exact-width bridge
    (reviewer Deliverable B): Round-45's fibre widths `(a, b, t)` and the EH setting's `(ℓ+m, ℓ, bits)` give the
    SAME group-fibre sum when the widths agree and the control outcomes have equal numeric value.  Proved by
    `subst` on the (fresh, local) primed widths, then `Fin.ext` on the control index — NO heavy cast algebra. -/
theorem groupFibre_width_bridge (a b t : Nat) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ)
    (P : Fin (2 ^ (a + b))) (a' b' t' : Nat) (ha : a' = a) (hb : b' = b) (ht : t' = t)
    (P' : Fin (2 ^ (a' + b'))) (hP : (P' : ℕ) = (P : ℕ)) :
    (∑ I : Fin (2 ^ t'), Complex.normSq (fiberCtrl a' b' t' c tgt I P' 0))
      = ∑ I : Fin (2 ^ t), Complex.normSq (fiberCtrl a b t c tgt I P 0) := by
  subst ha; subst hb; subst ht
  rw [show P' = P from Fin.ext hP]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.groupFibre_width_bridge

/-- **★★ Round 47 Deliverable C — the coefficient normalization on Round-45's EXACT ranges.**  The reviewer's
    hidden cast: Round-45's `hcnorm` ranges are `(2^wE)^nE1`, `(2^wE)^nE2`, while `ehInput_normSq_sum_eq_one`
    is over `2^(ℓ+m)`, `2^ℓ`.  Bridged by `pow_mul` + the width equalities `hA`, `hB` — NOT hand-waved. -/
theorem ehInput_hcnorm_eq (S : EHWeldSetting) (wE nE1 nE2 : Nat)
    (hA : nE1 * wE = S.ℓ + S.m) (hB : nE2 * wE = S.ℓ) :
    (∑ x ∈ Finset.range ((2 ^ wE) ^ nE1), ∑ y ∈ Finset.range ((2 ^ wE) ^ nE2),
        Complex.normSq (ehInput S.ℓ S.m x y)) = 1 := by
  have h1 : (2 ^ wE) ^ nE1 = 2 ^ (S.ℓ + S.m) := by rw [← pow_mul, Nat.mul_comm, hA]
  have h2 : (2 ^ wE) ^ nE2 = 2 ^ S.ℓ := by rw [← pow_mul, Nat.mul_comm, hB]
  rw [h1, h2]
  exact ehInput_normSq_sum_eq_one S.ℓ S.m

/-- **★ Round 47 Deliverable A — the good-outcome CONTROL event.**  The image of the EH good first-register
    outcomes `j` under the paired combine `j ↦ |j⟩ ⊗ |kPair j⟩`, as a control-register set of width `a + b`
    (`% 2^a`, `% 2^b` make the map total; on `goodOutcomes` they are identities under the width hypotheses). -/
noncomputable def goodPairControls (S : EHWeldSetting) (a b : Nat) : Finset (Fin (2 ^ (a + b))) :=
  (goodOutcomes S.ℓ S.m S.d).image (fun j =>
    kron_vec_combine (⟨j % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ a))
                     (⟨kPair S.ℓ S.m S.d j % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ b)))

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.ehInput_hcnorm_eq

/-- **★★★ Round 47 Deliverable B — the good-set group-fibre BRIDGE.**  Round-45's group-fibre sum over the
    good control set (Deliverable A) equals the EH ledger's summed good probability
    `∑_{goodOutcomes} groupGoodMeasProb S`.  `Finset.sum_image` (injective good→control map via
    `kron_vec_high_combine`) + per-term `groupFibre_width_bridge` (the outcome decomposes as `x_high = j`,
    `x_low = kPair j`, and the two fibre-widths agree by `hA`/`hB`/`ht`). -/
theorem adapter_goodPair_group_fibre_sum_eq
    (S : EHWeldSetting) (wE wM bits numWin nE1 nE2 : Nat)
    (hA : nE1 * wE = S.ℓ + S.m) (hB : nE2 * wE = S.ℓ)
    (ht : eBaseDefault wE wM bits numWin = S.bits) :
    (∑ x ∈ goodPairControls S (nE1 * wE) (nE2 * wE),
        ∑ I : Fin (2 ^ eBaseDefault wE wM bits numWin), Complex.normSq
          (fiberCtrl (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin) (ehInput S.ℓ S.m)
            (fun a b => ehModexpGroupTarget S.g S.y_inv S.N a b) I
            (kron_vec_combine (⟨x.val / 2 ^ (nE2 * wE), by
                refine Nat.div_lt_of_lt_mul ?_
                calc x.val < 2 ^ (nE1 * wE + nE2 * wE) := x.isLt
                  _ = 2 ^ (nE2 * wE) * 2 ^ (nE1 * wE) := by rw [pow_add, Nat.mul_comm]⟩ : Fin (2 ^ (nE1 * wE)))
              (⟨x.val % 2 ^ (nE2 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE2 * wE)))) 0))
      = ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j := by
  unfold goodPairControls
  rw [Finset.sum_image (by
    intro p hp q hq hpq
    have hpl : p < 2 ^ (nE1 * wE) := by rw [hA]; exact mem_goodOutcomes_lt S.ℓ S.m S.d p hp
    have hql : q < 2 ^ (nE1 * wE) := by rw [hA]; exact mem_goodOutcomes_lt S.ℓ S.m S.d q hq
    have := congrArg Fin.val (congrArg kron_vec_high hpq)
    rw [kron_vec_high_combine, kron_vec_high_combine] at this
    simpa [Nat.mod_eq_of_lt hpl, Nat.mod_eq_of_lt hql] using this)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjl : j < 2 ^ (nE1 * wE) := by rw [hA]; exact mem_goodOutcomes_lt S.ℓ S.m S.d j hj
  have hkl : kPair S.ℓ S.m S.d j < 2 ^ (nE2 * wE) := by
    rw [hB]; exact kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj
  -- the combine index at x = combineMap j is `combine ⟨j⟩ ⟨kPair j⟩` (Round-45 widths)
  have hhi : (kron_vec_combine (⟨j % 2 ^ (nE1 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE1 * wE)))
        (⟨kPair S.ℓ S.m S.d j % 2 ^ (nE2 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE2 * wE)))).val
        / 2 ^ (nE2 * wE) = j := by
    have := congrArg Fin.val (kron_vec_high_combine
      (⟨j % 2 ^ (nE1 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE1 * wE)))
      (⟨kPair S.ℓ S.m S.d j % 2 ^ (nE2 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE2 * wE))))
    simpa [kron_vec_high, Nat.mod_eq_of_lt hjl] using this
  have hlo : (kron_vec_combine (⟨j % 2 ^ (nE1 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE1 * wE)))
        (⟨kPair S.ℓ S.m S.d j % 2 ^ (nE2 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE2 * wE)))).val
        % 2 ^ (nE2 * wE) = kPair S.ℓ S.m S.d j := by
    have := congrArg Fin.val (kron_vec_low_combine
      (⟨j % 2 ^ (nE1 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE1 * wE)))
      (⟨kPair S.ℓ S.m S.d j % 2 ^ (nE2 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE2 * wE))))
    simpa [kron_vec_low, Nat.mod_eq_of_lt hkl] using this
  rw [groupGoodMeasProb, dif_pos hj, groupFibreSum]
  rw [groupFibre_width_bridge (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin) (ehInput S.ℓ S.m)
      (fun a b => ehModexpGroupTarget S.g S.y_inv S.N a b)
      (kron_vec_combine (⟨_, hjl⟩ : Fin (2 ^ (nE1 * wE))) (⟨_, hkl⟩ : Fin (2 ^ (nE2 * wE))))
      (S.ℓ + S.m) S.ℓ S.bits hA.symm hB.symm ht.symm
      (kron_vec_combine (⟨j, mem_goodOutcomes_lt S.ℓ S.m S.d j hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
        (⟨kPair S.ℓ S.m S.d j, kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj⟩ : Fin (2 ^ S.ℓ)))
      (by
        show (j : ℕ) * 2 ^ S.ℓ + kPair S.ℓ S.m S.d j = j * 2 ^ (nE2 * wE) + kPair S.ℓ S.m S.d j
        rw [hB])]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  congr 2
  apply Fin.ext
  show (kron_vec_combine (⟨j % 2 ^ (nE1 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE1 * wE)))
        (⟨kPair S.ℓ S.m S.d j % 2 ^ (nE2 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE2 * wE)))).val
        / 2 ^ (nE2 * wE) * 2 ^ (nE2 * wE)
      + (kron_vec_combine (⟨j % 2 ^ (nE1 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE1 * wE)))
        (⟨kPair S.ℓ S.m S.d j % 2 ^ (nE2 * wE), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (nE2 * wE)))).val
        % 2 ^ (nE2 * wE)
      = j * 2 ^ (nE2 * wE) + kPair S.ℓ S.m S.d j
  rw [hhi, hlo]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.adapter_goodPair_group_fibre_sum_eq

/-- **★★★ Round 47 Deliverable D — the physical `≥ 1/8 − error` SUCCESS capstone (exact-width).**  For the
    LITERAL folded two-base oracle + real bit-reversal adapter + coherent two-register QFT, evaluated on the EH
    uniform input `ehInput S.ℓ S.m` with `N,g,y_inv := S.N,S.g,S.y_inv`, the physical good-outcome probability
    over the good control set is `≥ 1/8 − 2·(nE1+nE2)·√(4·(2·numWin/2^cm))` under `EHNoWrap S` (GE2021's
    `ℓ = m−20`).  Chains `adapter_post_qft_group_fibre_good_transfer` (physical ≥ group-fibre − error) with the
    good-set bridge `adapter_goodPair_group_fibre_sum_eq`, the EH `≥ 1/8`, and the `ehInput` normalization.

    ★ EXACT-WIDTH: this carries the width equalities `hA : nE1·wE = ℓ+m`, `hB : nE2·wE = ℓ`,
    `ht : eBaseDefault = bits` as HYPOTHESES — they are NOT discharged from concrete GE2021 parameters
    (`n_e = m+2ℓ`, `ℓ = m−20`), where `wE`-window grouping need not divide `ℓ+m`/`ℓ`; a padded/partial-window
    bridge remains for the concrete GE2021 path.  Still coherent-QFT semantic success, NOT the paper's
    semi-classical QFT; no resource counting. -/
theorem adapter_post_qft_physical_good_prob_ge_eighth_minus_error_of_noWrap_exactWidth
    (S : EHWeldSetting) (wE wM bits numWin nE1 nE2 cm ginv y_inv_inv : Nat)
    (hwE : 0 < wE) (hwM : 0 < wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hnw' : 0 < numWin) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2)
    (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + numWin * S.N ≤ 2 ^ bits)
    (hle : (nE1 + nE2) * wE ≤ expTopIdx wE wM bits numWin (nE1 + nE2))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefault wE wM bits numWin)
    (hA : nE1 * wE = S.ℓ + S.m) (hB : nE2 * wE = S.ℓ) (ht : eBaseDefault wE wM bits numWin = S.bits)
    (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑(nE1 + nE2)) * Real.sqrt (4 * (1 * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S (nE1 * wE) (nE2 * wE),
          prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (nE1 * wE + nE2 * wE)) x.val)
            (uc_eval (liftedTwoRegQFT (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
              * (uc_eval (flatControlBitReverse (nE1 * wE) (nE2 * wE) (eBaseDefault wE wM bits numWin))
                  * colReindex (adapterDim_eq wE wM bits numWin nE1 nE2).symm
                      (permState (cosetBandSwap wE wM bits numWin (nE1 + nE2))
                        (uc_eval (FormalRV.BQAlgo.Gate.toUCom (expTopIdx wE wM bits numWin (nE1 + nE2))
                            (ehTwoBaseWindowedInPlaceReducedFold wE wM bits S.N numWin nE1 nE2 S.g ginv
                              S.y_inv y_inv_inv))
                          * foldIdealState wE wM bits numWin (nE1 + nE2) S.N cm (mixedSchedule S.g S.y_inv wE nE2)
                              (cFlat wE nE2 (ehInput S.ℓ S.m)) 0)))) := by
  have hN1 : 1 < S.N := S.h_N
  have hN0 : 0 < S.N := by omega
  have hR45 := adapter_post_qft_group_fibre_good_transfer wE wM bits S.N numWin nE1 nE2 S.g ginv S.y_inv
    y_inv_inv cm (ehInput S.ℓ S.m) hwE hwM hb1 hbits hN0 hnw' hN1 hnE1 hnE2 hgg hyi hbudget hle
    hfit0 hfitAll hfitT (le_of_eq (ehInput_hcnorm_eq S wE nE1 nE2 hA hB))
    (goodPairControls S (nE1 * wE) (nE2 * wE))
  rw [adapter_goodPair_group_fibre_sum_eq S wE wM bits numWin nE1 nE2 hA hB ht,
      ehInput_hcnorm_eq S wE nE1 nE2 hA hB] at hR45
  linarith [hR45, eh_group_fibre_good_sum_ge_eighth_of_noWrap S hnw]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.adapter_post_qft_physical_good_prob_ge_eighth_minus_error_of_noWrap_exactWidth

/-- **★★★ Round 48 — CONCRETE-WIDTH success by EXACT WINDOW TILING (`wE ∣ ℓ+m`, `wE ∣ ℓ`).**  The concrete,
    parameter-discharged form of the capstone: when the window width `wE` DIVIDES both EH exponent widths, the
    windows tile them EXACTLY (`nE1 := (ℓ+m)/wE`, `nE2 := ℓ/wE`, so `nE1·wE = ℓ+m`, `nE2·wE = ℓ` by
    `Nat.div_mul_cancel` — the total exponent register is EXACTLY `n_e = m+2ℓ`).  The width hypotheses of the
    exact-width capstone are then DISCHARGED, not carried.  Physical good prob `≥ 1/8 − error` under `EHNoWrap S`.

    ★ HONEST NOTE (reviewer Deliverable A–D, register-PADDING, is INVALID):  the alternative "cover" route
    `ℓ+m ≤ nE1·wE` that PADS the exponent register does NOT work: `qftCtrlAmp a b = kron_vec (IQFT_matrix a·|x⟩)
    (IQFT_matrix b·|y⟩)` uses the FULL-width inverse QFT, so widening `nE1·wE > ℓ+m` widens the IQFT and MOVES
    the QPE good outcomes to `≈ j·2^(nE1·wE−(ℓ+m))` (high bits), off the low-bit EH-embedded `goodPairControls`
    set.  Zeroing the off-support COEFFICIENTS does not fix the QFT WIDTH, so the padded group-fibre bridge is
    FALSE, not merely unproven.  The correct concrete path is EXACT TILING (this theorem) or a PARTIAL-WINDOW
    oracle keeping the register at exactly `n_e` (a separate open construction). -/
theorem adapter_post_qft_physical_good_prob_ge_eighth_of_noWrap_exactWindow_of_dvd
    (S : EHWeldSetting) (wE wM bits numWin cm ginv y_inv_inv : Nat)
    (hwE : 0 < wE) (hwM : 0 < wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hnw' : 0 < numWin) (hgg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hbudget : S.N + (2 ^ cm - 1) * S.N + numWin * S.N ≤ 2 ^ bits)
    (hd1 : wE ∣ (S.ℓ + S.m)) (hd2 : wE ∣ S.ℓ)
    (hle : ((S.ℓ + S.m) / wE + S.ℓ / wE) * wE
        ≤ expTopIdx wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE))
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitAll : ∀ r : Fin S.N, r.val + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hfitT : ∀ r, r < S.N → r + (2 ^ cm - 1) * S.N < 2 ^ eBaseDefault wE wM bits numWin)
    (ht : eBaseDefault wE wM bits numWin = S.bits) (hnw : EHNoWrap S) :
    (1 / 8 : ℝ) - 2 * (↑((S.ℓ + S.m) / wE + S.ℓ / wE)) * Real.sqrt (4 * (1 * (2 * (numWin : ℝ) / 2 ^ cm)))
      ≤ ∑ x ∈ goodPairControls S ((S.ℓ + S.m) / wE * wE) (S.ℓ / wE * wE),
          prob_partial_meas (FormalRV.SQIRPort.basis_vector
              (2 ^ ((S.ℓ + S.m) / wE * wE + S.ℓ / wE * wE)) x.val)
            (uc_eval (liftedTwoRegQFT ((S.ℓ + S.m) / wE * wE) (S.ℓ / wE * wE)
                (eBaseDefault wE wM bits numWin))
              * (uc_eval (flatControlBitReverse ((S.ℓ + S.m) / wE * wE) (S.ℓ / wE * wE)
                  (eBaseDefault wE wM bits numWin))
                  * colReindex (adapterDim_eq wE wM bits numWin ((S.ℓ + S.m) / wE) (S.ℓ / wE)).symm
                      (permState (cosetBandSwap wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE))
                        (uc_eval (FormalRV.BQAlgo.Gate.toUCom
                            (expTopIdx wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE))
                            (ehTwoBaseWindowedInPlaceReducedFold wE wM bits S.N numWin ((S.ℓ + S.m) / wE)
                              (S.ℓ / wE) S.g ginv S.y_inv y_inv_inv))
                          * foldIdealState wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE) S.N cm
                              (mixedSchedule S.g S.y_inv wE (S.ℓ / wE))
                              (cFlat wE (S.ℓ / wE) (ehInput S.ℓ S.m)) 0)))) := by
  have hℓpos : 0 < S.ℓ := S.h_ℓ
  exact adapter_post_qft_physical_good_prob_ge_eighth_minus_error_of_noWrap_exactWidth S wE wM bits numWin
    ((S.ℓ + S.m) / wE) (S.ℓ / wE) cm ginv y_inv_inv hwE hwM hb1 hbits hnw'
    (Nat.div_pos (Nat.le_of_dvd (by omega) hd1) hwE) (Nat.div_pos (Nat.le_of_dvd hℓpos hd2) hwE)
    hgg hyi hbudget hle hfit0 hfitAll hfitT (Nat.div_mul_cancel hd1) (Nat.div_mul_cancel hd2) ht hnw

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.adapter_post_qft_physical_good_prob_ge_eighth_of_noWrap_exactWindow_of_dvd

/-- **★★ Round 49 Deliverable A — the prepared input `foldIdealState … 0` FACTORS as (two-coset DATA band) ⊗
    (exponent superposition).**  `foldIdealState … 0 = kron_vec (dataBandStateTwo … 0 1 0) (∑ₑ c e • expBasis e)`:
    the multiplicand residue at pass 0 is `1` (`mulResidue … 0 = 1`), and the data band is exponent-independent
    (`dataBandStateTwo_e_indep`), so the exponent register factors out cleanly.  This EXPOSES exactly what a
    syntactic state-prep circuit must produce from `|0…0⟩`: the exponent superposition `∑ₑ c e • |e⟩` (Hadamards
    for the uniform `ehInput`), tensored with the two-coset data band holding residues `0` (accumulator) and `1`
    (multiplicand) — the latter preparable by TWO `RunwayPrepCore.cosetStatePrep` circuits.  The full syntactic
    prep circuit + its `uc_eval · |0…0⟩ = foldIdealState … 0` weld (matching the interleaved `expMulInputAccOf`
    footprint layout) is the remaining construction (ledger). -/
theorem foldIdealState_zero_eq_kron (wE wM bits numWin numExpWin N cm : Nat) (schedule : ℕ → ℕ) (c : ℕ → ℂ) :
    foldIdealState wE wM bits numWin numExpWin N cm schedule c 0
      = kron_vec (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v))
          (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e • expBasis (numExpWin * wE) e) := by
  have hper : ∀ e,
      cosetBandStateTwo wE wM bits numWin numExpWin N cm 0 (mulResidue wE schedule N e 0) e
        = kron_vec (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v))
            (expBasis (numExpWin * wE) e) := by
    intro e
    rw [show mulResidue wE schedule N e 0 = 1 from rfl, cosetBandStateTwo_eq_kron,
        dataBandStateTwo_e_indep wE wM bits numWin numExpWin N cm 0 1 e 0 (fun v => v)]
  unfold foldIdealState cosetBandStateTwoExpSuperR
  simp_rw [hper]
  have hdist : kron_vec (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v))
        (∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin), c e • expBasis (numExpWin * wE) e)
      = ∑ e ∈ Finset.range ((2 ^ wE) ^ numExpWin),
          kron_vec (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v))
            (c e • expBasis (numExpWin * wE) e) := by
    funext i col
    rw [Matrix.sum_apply, kron_vec_apply, Matrix.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e _ => (kron_vec_apply _ _ i col).symm)
  rw [hdist]
  exact Finset.sum_congr rfl (fun e _ =>
    (kron_vec_smul_right (c e) _ (expBasis (numExpWin * wE) e)).symm)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.foldIdealState_zero_eq_kron

/-- **★★ Round 50 — the EXPONENT half of the prep is a SYNTACTIC Hadamard circuit.**  The uniform exponent
    superposition `∑ₑ (1/√2ⁿ) • expBasis n e` (the exponent factor of `foldIdealState … 0` for the uniform EH
    input, when `n = numExpWin·wE = 2ℓ+m` so the amplitude matches) IS `uc_eval (npar_H n) · |0…0⟩` — parallel
    Hadamards on the exponent register.  `uc_eval_npar_H_basis0` gives the uniform sum `(1/√2ⁿ)∑ₓ|x⟩`, reindexed
    onto `∑ₑ|bitReverseVal e⟩` (the `expBasis` encoding) by the bit-reversal involution.  This is the concrete
    `uc_eval prep · basis0` for the EXPONENT band; the DATA band prep (two-coset `dataBandStateTwo … 0 1 0` on
    the strided `expMulInputAccOf` footprint) remains (ledger). -/
theorem expSuper_uniform_eq_npar_H_prep (n : Nat) (hn : 0 < n) :
    (∑ e ∈ Finset.range (2 ^ n), ((1 : ℂ) / Real.sqrt (2 ^ n : ℝ)) • expBasis n e)
      = uc_eval (FormalRV.Framework.BaseUCom.npar_H n : FormalRV.Framework.BaseUCom (n + 0))
          * basis0 (n + 0) := by
  rw [uc_eval_npar_H_basis0 n 0 hn, ← Finset.smul_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun e => expBasis n e) (2 ^ n)]
  refine Finset.sum_nbij'
    (fun e => (⟨bitReverseVal n e.val, bitReverseVal_lt n e.val⟩ : Fin (2 ^ n)))
    (fun x => (⟨bitReverseVal n x.val, bitReverseVal_lt n x.val⟩ : Fin (2 ^ n)))
    ?_ ?_ ?_ ?_ ?_
  · intro e _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_univ _
  · intro e _; exact Fin.ext (bitReverseVal_involutive n e.val e.isLt)
  · intro x _; exact Fin.ext (bitReverseVal_involutive n x.val x.isLt)
  · intro e _
    show expBasis n e.val = basis_vector (2 ^ (n + 0)) ((bitReverseVal n e.val) * 2 ^ 0)
    unfold expBasis
    simp only [Nat.add_zero, pow_zero, Nat.mul_one, f_to_vec_lsb_testBit_eq_basis_bitReverse]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.expSuper_uniform_eq_npar_H_prep

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess
