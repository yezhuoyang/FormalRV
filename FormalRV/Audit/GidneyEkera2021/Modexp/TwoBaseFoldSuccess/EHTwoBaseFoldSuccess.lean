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
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapter
import FormalRV.Shor.EkeraHastad.EkeraHastadCircuit
import FormalRV.Shor.EkeraHastad.EkeraEndToEnd
import FormalRV.Audit.GidneyEkera2021.Setting.EHNoWrapReindex
namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess

open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.QFT.TwoRegisterQFT (fiberCtrl liftedTwoRegQFT)
open FormalRV.Framework
  (uc_eval kron_vec_combine kron_vec_high kron_vec_low kron_vec_high_combine kron_vec_low_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair)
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
open FormalRV.SQIRPort (map_qubits)
open FormalRV.QFT.TwoRegisterQFT (uc_eval_map_qubits_shift_kron_vec)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset
  (dataEnc2 bandEmbed2 bandEmbed2_val cosetBandStateTwo_apply_embed2)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (kron_vec_apply_at expBasis_at_bitRev)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset (dataEnc2_injective)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (hWindow npar_H_sum_over_hWindow)
open FormalRV.Shor.GidneyInPlace.UCEvalBridge (uc_eval_basis_agree)
open FormalRV.Shor.GidneyInPlace.GatePerm (gateToPerm)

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

/-! ### Round 51 Deliverable B — the two-coset DATA band `dataBandStateTwo … 0 1 0 id` as an explicit PLACED
    computational-basis superposition, on the actual `expMulInputAccOf` footprint.  This is the target a data-prep
    circuit must realize: it EXHIBITS the support (the injective placement image `dataEnc2 va vy` over the two
    coset windows) and the amplitudes (`(1/√2^cm)²`) — accumulator `va ∈ cosetWindow … 0`, multiplicand
    `vy ∈ cosetWindow … 1`, everything else fixed by `expMulInputAccOf`. -/

/-- **★★ Round 51 Deliverable B — the PLACED-BASIS layout of the two-coset data band.**  `dataBandStateTwo … 0 1 0
    id` is EXACTLY a uniform (amplitude `(1/√2^cm)²`) superposition of computational-basis states at the placed
    data-encoding indices `dataEnc2 … va vy`, ranging over the accumulator coset window (residue `0`) and the
    multiplicand coset window (residue `1`).  Definitional: `f_to_vec eBase f = basis_vector (2^eBase)
    (funbool_to_nat eBase f)` and `(dataEnc2 … va vy).val = funbool_to_nat eBase (expMulInputAccOf … va vy 0)`. -/
theorem dataBandStateTwo_eq_dataEnc2_basisSum (wE wM bits numWin numExpWin N cm : Nat) :
    dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v)
      = ∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            basis_vector (2 ^ eBaseDefault wE wM bits numWin)
              (dataEnc2 wE wM bits numWin numExpWin (va : Nat) (vy : Nat)).val := by
  refine Finset.sum_congr rfl (fun va _ => Finset.sum_congr rfl (fun vy _ => ?_))
  rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_eq_dataEnc2_basisSum

/-- **★★ Round 51 Deliverable B — the two-coset data-band amplitude CLASSIFIER at a placed index.**  Evaluated at
    the injective placement `dataEnc2 … za zy`, the data band carries the product uniform amplitude `(1/√2^cm)²`
    exactly when both coordinates lie in their coset windows (accumulator `za ∈ W₀`, multiplicand `zy ∈ W₁`), and
    `0` otherwise.  Derived from the full-footprint classifier `cosetBandStateTwo_apply_embed2` by peeling the
    (fixed, `e = 0`) exponent factor via `cosetBandStateTwo_eq_kron` + `kron_vec_apply_at` + `expBasis_at_bitRev`
    (the exponent basis `|0⟩` reads `1` at its own bit-reversed index). -/
theorem dataBandStateTwo_apply_dataEnc2 (wE wM bits numWin numExpWin N cm : Nat)
    (hbits : numWin * wM = bits) (za zy : Fin (2 ^ bits)) :
    dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v)
        (dataEnc2 wE wM bits numWin numExpWin (za : Nat) (zy : Nat)) 0
      = (if za ∈ cosetWindow (2 ^ bits) N cm 0 ∧ zy ∈ cosetWindow (2 ^ bits) N cm 1
          then ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) else 0) := by
  have hval := cosetBandStateTwo_apply_embed2 wE wM bits numWin numExpWin N cm 0 1 0 hbits za zy
  rw [cosetBandStateTwo_eq_kron wE wM bits numWin numExpWin N cm 0 1 0,
      kron_vec_apply_at wE wM bits numWin numExpWin
        (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v))
        (expBasis (numExpWin * wE) 0)
        (dataEnc2 wE wM bits numWin numExpWin (za : Nat) (zy : Nat))
        ⟨bitReverseVal (numExpWin * wE) 0, bitReverseVal_lt _ _⟩
        (bandEmbed2 wE wM bits numWin numExpWin 0 (za, zy))
        (bandEmbed2_val wE wM bits numWin numExpWin 0 (za, zy)),
      expBasis_at_bitRev, mul_one] at hval
  exact hval

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_apply_dataEnc2

/-! ### Round 51 Deliverable A — the FULL-REGISTER exponent placement leg, a real circuit acting on `|0…0⟩` of
    the exponent band while leaving the data band untouched. -/

/-- The `BaseUCom n` form of Round 50's exponent prep (dropping the `+ 0` residual so the shift-lift lemma
    applies): `uc_eval (npar_H n) · |0…0⟩ = ∑ₑ (1/√2ⁿ) • expBasis n e`. -/
theorem npar_H_basis0_eq_expSuper (n : Nat) (hn : 0 < n) :
    uc_eval (FormalRV.Framework.BaseUCom.npar_H n : FormalRV.Framework.BaseUCom n) * basis0 n
      = ∑ e ∈ Finset.range (2 ^ n), ((1 : ℂ) / Real.sqrt (2 ^ n : ℝ)) • expBasis n e :=
  (expSuper_uniform_eq_npar_H_prep n hn).symm

/-- **★★ Round 51 Deliverable A — the exponent placement circuit.**  Parallel Hadamards `npar_H (numExpWin·wE)`
    lifted (`map_qubits (·+eBase)`) onto the exponent register `[eBase, expTopIdx)` of the full footprint — a
    genuine `BaseUCom (eBaseDefault + numExpWin·wE) = BaseUCom (expTopIdx …)` circuit. -/
noncomputable def expPlacementPrep (wE wM bits numWin numExpWin : Nat) :
    FormalRV.Framework.BaseUCom (eBaseDefault wE wM bits numWin + numExpWin * wE) :=
  map_qubits (fun q => eBaseDefault wE wM bits numWin + q)
    (FormalRV.Framework.BaseUCom.npar_H (numExpWin * wE)
      : FormalRV.Framework.BaseUCom (numExpWin * wE))

/-- **★★★ Round 51 Deliverable A — the FULL-REGISTER exponent placement weld.**  Applying `expPlacementPrep` to
    `(data band) ⊗ |0…0⟩` (any data state on the low `eBase` wires, `|0…0⟩` on the exponent register) yields
    `(data band) ⊗ (uniform exponent superposition)` — a genuine `uc_eval prep · kron_vec data basis0` identity
    lifting Round 50's isolated exponent prep onto the actual full register, with the DATA register identity.
    Via `uc_eval_map_qubits_shift_kron_vec` (the low-register kron factorization) + `npar_H_basis0_eq_expSuper`. -/
theorem expPlacement_kron_weld (wE wM bits numWin numExpWin : Nat) (hn : 0 < numExpWin * wE)
    (data : Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ) :
    uc_eval (expPlacementPrep wE wM bits numWin numExpWin)
        * kron_vec data (basis0 (numExpWin * wE))
      = kron_vec data
          (∑ e ∈ Finset.range (2 ^ (numExpWin * wE)),
            ((1 : ℂ) / Real.sqrt (2 ^ (numExpWin * wE) : ℝ)) • expBasis (numExpWin * wE) e) := by
  unfold expPlacementPrep
  rw [uc_eval_map_qubits_shift_kron_vec
        (FormalRV.Framework.BaseUCom.npar_H (numExpWin * wE)
          : FormalRV.Framework.BaseUCom (numExpWin * wE))
        (FormalRV.Framework.BaseUCom.npar_H_well_typed (numExpWin * wE) (le_refl _) hn)
        data (basis0 (numExpWin * wE)),
      npar_H_basis0_eq_expSuper (numExpWin * wE) hn]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.expPlacement_kron_weld

/-! ### Round 51 Deliverable D — the PARTIAL prepared-input weld.  The exponent register is now synthesized from
    `|0…0⟩` by a real circuit; the data band remains the semantic `dataBandStateTwo` (its own from-`|0⟩` prep is
    the remaining hard construction — the strided/interleaved `expMulInputAccOf` placement, ledger item 5). -/

/-- **★★★ Round 51 Deliverable D — `foldIdealState … 0` IS the exponent-Hadamard circuit applied to
    `(two-coset data band) ⊗ |0…0⟩`**, for any uniform-amplitude coefficient table (the exact-window EH input).
    `foldIdealState … 0 = uc_eval (expPlacementPrep …) · kron_vec (dataBandStateTwo … 0 1 0 id) (basis0 …)`.
    Combines `foldIdealState_zero_eq_kron` (the fold factors as data ⊗ exponent super) with `expPlacement_kron_weld`
    (the exponent super IS `uc_eval prep · |0…0⟩`), matching the uniform coefficient via `hc`.  This literally
    exhibits `uc_eval prep · kron_vec dataState basis0`: HALF the from-`|0…0⟩` prep (the exponent leg) is a
    syntactic circuit; the data leg is still the semantic two-coset band (Deliverable C, open). -/
theorem foldIdealState_zero_eq_expPlacement_prep
    (wE wM bits numWin numExpWin N cm : Nat) (schedule : ℕ → ℕ) (c : ℕ → ℂ)
    (hn : 0 < numExpWin * wE)
    (hc : ∀ e ∈ Finset.range (2 ^ (numExpWin * wE)),
        c e = (1 : ℂ) / Real.sqrt (2 ^ (numExpWin * wE) : ℝ)) :
    foldIdealState wE wM bits numWin numExpWin N cm schedule c 0
      = uc_eval (expPlacementPrep wE wM bits numWin numExpWin)
          * kron_vec (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v))
              (basis0 (numExpWin * wE)) := by
  rw [foldIdealState_zero_eq_kron, expPlacement_kron_weld wE wM bits numWin numExpWin hn]
  refine congrArg
    (fun z => kron_vec (dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v)) z) ?_
  have hpow : (2 ^ wE) ^ numExpWin = 2 ^ (numExpWin * wE) := by rw [← pow_mul, Nat.mul_comm]
  rw [hpow]
  exact Finset.sum_congr rfl (fun e he => by rw [hc e he])

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.foldIdealState_zero_eq_expPlacement_prep

/-- **★★★ Round 51 Deliverable E — the EXACT-WINDOW EH input `foldIdealState …` IS the exponent-Hadamard circuit
    on `(two-coset data band) ⊗ |0…0⟩`.**  Specializes the partial prep weld to the concrete exact-window EH
    coefficient table `cFlat wE (ℓ/wE) (ehInput ℓ m)`: at exact tiling (`wE ∣ ℓ+m`, `wE ∣ ℓ`) the exponent
    register width `numExpWin·wE = 2ℓ+m`, so the uniform amplitude `1/√2^(2ℓ+m)` matches `1/√2^(numExpWin·wE)`
    (discharging `hc`).  The literal input to the R48 exact-window capstone. -/
theorem foldIdealState_ehInput_exactWindow_eq_expPlacement_prep
    (S : EHWeldSetting) (wE wM bits numWin cm : Nat)
    (hd1 : wE ∣ (S.ℓ + S.m)) (hd2 : wE ∣ S.ℓ) :
    foldIdealState wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE) S.N cm
        (mixedSchedule S.g S.y_inv wE (S.ℓ / wE)) (cFlat wE (S.ℓ / wE) (ehInput S.ℓ S.m)) 0
      = uc_eval (expPlacementPrep wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE))
          * kron_vec
              (dataBandStateTwo wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE) S.N cm 0 1 0 (fun v => v))
              (basis0 (((S.ℓ + S.m) / wE + S.ℓ / wE) * wE)) := by
  have hwidth : ((S.ℓ + S.m) / wE + S.ℓ / wE) * wE = 2 * S.ℓ + S.m := by
    rw [Nat.add_mul, Nat.div_mul_cancel hd1, Nat.div_mul_cancel hd2]; ring
  refine foldIdealState_zero_eq_expPlacement_prep wE wM bits numWin
    ((S.ℓ + S.m) / wE + S.ℓ / wE) S.N cm _ _ ?_ ?_
  · rw [hwidth]; have := S.h_m; omega
  · intro e _
    simp only [cFlat, ehInput]
    rw [hwidth]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.foldIdealState_ehInput_exactWindow_eq_expPlacement_prep

/-! ### Round 51 — honest scope of Deliverable E (full capstone-from-`|0…0⟩`).
    `foldIdealState_ehInput_exactWindow_eq_expPlacement_prep` proves the R48 exact-window capstone's LITERAL
    physical input `foldIdealState wE wM bits numWin … (cFlat wE (ℓ/wE) (ehInput ℓ m)) 0` EQUALS
    `uc_eval (expPlacementPrep …) · kron_vec (dataBandStateTwo … 0 1 0 id) (basis0 …)` — the exponent register is
    a REAL Hadamard circuit acting on `|0…0⟩`, the data band still the semantic two-coset state.  Substituting it
    into `adapter_post_qft_physical_good_prob_ge_eighth_of_noWrap_exactWindow_of_dvd` gives the ≥ 1/8 − error bound
    with the exponent leg synthesized from zero.  (A single restated capstone theorem is only a `rw` away, but the
    inner `uc_eval expPlacementPrep · kron_vec … : Matrix (Fin (2^(eBaseDefault + numExpWin·wE))) …` and the outer
    `uc_eval (Gate.toUCom (expTopIdx …) …)` differ by the `expTopIdx = eBaseDefault + numExpWin·wE` DEF-unfold,
    which HMul instance synthesis will not perform at reducible transparency; the substitution is therefore kept
    as the input-equality above rather than a dimension-cast-laden restatement.)  The remaining gap to a FULL
    from-`|0…0⟩` prep is the DATA-band circuit `uc_eval dataPrep · |0…0⟩ = dataBandStateTwo … 0 1 0 id` on the
    strided/interleaved `expMulInputAccOf` footprint (Deliverable C) — its placed-basis-sum target is exhibited by
    `dataBandStateTwo_eq_dataEnc2_basisSum`, but the reindex from two contiguous `RunwayPrepCore.cosetStatePrep`
    outputs onto the interleaved augend band is unbuilt (ledger item 5). -/

/-! ### Round 52 — the DATA-prep target in prep-consumable form (the reviewer's "finite support lemmas").
    Toward the actual data-prep circuit `uc_eval twoCosetDataPrep · basis0 (eBaseDefault …) = dataBandStateTwo …
    0 1 0 id`, these lemmas rewrite the two-coset data band as an EXPLICIT uniform superposition over the placed
    indices `dataEnc2 … (ja·N) (1+jy·N)` for `ja, jy < 2^cm` — the accumulator value `ja·N` (residue 0) and the
    multiplicand value `1+jy·N` (residue 1), exactly the pair-index target a Hadamard(`2·cm`)+permutation prep
    produces — and prove that placement is injective (`|target| = 2^(2·cm)`, the cardinality a window-permutation
    needs).  The remaining gap is the permutation circuit itself (see the honest note below). -/

/-- **★ Round 52 — coset-window sum reindexed to `range (2^cm)`.**  A sum over the coset window
    `cosetWindow (2^bits) N cm r` of any function of the representative's Nat value equals the sum over
    `j ∈ range (2^cm)` of the value `r + j·N` — the window is exactly `{r + j·N : j < 2^cm}`
    (`mem_cosetWindow`), reindexed by the clean map `j ↦ ⟨r + j·N⟩` (no division). -/
theorem sum_cosetWindow_eq_range {M : Type*} [AddCommMonoid M] (bits N cm r : Nat)
    (hN : 0 < N) (hfit : r + (2 ^ cm - 1) * N < 2 ^ bits) (g0 : Nat → M) :
    ∑ v ∈ cosetWindow (2 ^ bits) N cm r, g0 (v : Nat)
      = ∑ j ∈ Finset.range (2 ^ cm), g0 (r + j * N) := by
  have hbound : ∀ j : Fin (2 ^ cm), r + j.val * N < 2 ^ bits := by
    intro j
    have hjle : j.val * N ≤ (2 ^ cm - 1) * N :=
      Nat.mul_le_mul (by have := j.isLt; omega) (le_refl N)
    omega
  rw [← Fin.sum_univ_eq_sum_range (fun j => g0 (r + j * N)) (2 ^ cm)]
  refine (Finset.sum_bij (fun (j : Fin (2 ^ cm)) _ => (⟨r + j.val * N, hbound j⟩ : Fin (2 ^ bits)))
      ?_ ?_ ?_ ?_).symm
  · intro j _
    rw [mem_cosetWindow (2 ^ bits) N cm r hN]
    exact ⟨j.val, j.isLt, rfl⟩
  · intro j _ j' _ hjj
    have hval : r + j.val * N = r + j'.val * N := congrArg Fin.val hjj
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hN (by omega))
  · intro v hv
    obtain ⟨j, hj, hjeq⟩ := (mem_cosetWindow (2 ^ bits) N cm r hN v).mp hv
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext hjeq.symm⟩
  · intro j _
    rfl

/-- **★ Round 52 — the two-coset window double sum reindexed to `range (2^cm) × range (2^cm)`.** -/
theorem sum_cosetWindow2_eq_range2 {M : Type*} [AddCommMonoid M] (bits N cm : Nat)
    (hN : 0 < N) (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits)
    (h : Nat → Nat → M) :
    (∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
        h (va : Nat) (vy : Nat))
      = ∑ ja ∈ Finset.range (2 ^ cm), ∑ jy ∈ Finset.range (2 ^ cm), h (ja * N) (1 + jy * N) := by
  rw [sum_cosetWindow_eq_range bits N cm 0 hN (by simpa using hfit0)
        (fun a => ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1, h a (vy : Nat))]
  refine Finset.sum_congr rfl (fun ja _ => ?_)
  rw [sum_cosetWindow_eq_range bits N cm 1 hN hfit1 (fun b => h (0 + ja * N) b), Nat.zero_add]

/-- **★★ Round 52 HEADLINE — the two-coset DATA band as an explicit placed pair-index superposition.**
    `dataBandStateTwo … 0 1 0 id` is EXACTLY a `(1/√2^cm)²`-uniform superposition over the placed indices
    `dataEnc2 … (ja·N) (1+jy·N)`, `ja, jy < 2^cm`: the accumulator carries residue-0 value `ja·N`, the
    multiplicand residue-1 value `1+jy·N` — the concrete pair-index target a `npar_H(2·cm)`-then-place prep must
    realize (reviewer's step 2).  Combines `dataBandStateTwo_eq_dataEnc2_basisSum` with the window reindex. -/
theorem dataBandStateTwo_eq_pairIndex_sum (wE wM bits numWin numExpWin N cm : Nat)
    (hN : 0 < N) (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v)
      = ∑ ja ∈ Finset.range (2 ^ cm), ∑ jy ∈ Finset.range (2 ^ cm),
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            basis_vector (2 ^ eBaseDefault wE wM bits numWin)
              (dataEnc2 wE wM bits numWin numExpWin (ja * N) (1 + jy * N)).val := by
  rw [dataBandStateTwo_eq_dataEnc2_basisSum]
  exact sum_cosetWindow2_eq_range2 bits N cm hN hfit0 hfit1
    (fun a b => ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
      basis_vector (2 ^ eBaseDefault wE wM bits numWin)
        (dataEnc2 wE wM bits numWin numExpWin a b).val)

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_eq_pairIndex_sum

/-- **★★ Round 52 — the placed pair-index target is INJECTIVE** (so its image has cardinality `2^(2·cm)`, the
    count a window-bijecting permutation gate needs).  `(ja, jy) ↦ dataEnc2 … (ja·N) (1+jy·N)` is injective on
    `[0,2^cm) × [0,2^cm)`: `N > 0` recovers `(ja, jy)` from the accumulator/multiplicand values, and
    `dataEnc2_injective` recovers the value pair from the placed footprint index. -/
theorem pairIndex_injOn (wE wM bits numWin numExpWin N cm : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    Set.InjOn (fun p : ℕ × ℕ => dataEnc2 wE wM bits numWin numExpWin (p.1 * N) (1 + p.2 * N))
      (↑(Finset.range (2 ^ cm) ×ˢ Finset.range (2 ^ cm))) := by
  intro p hp q hq hpq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp hq
  have hbnd : ∀ a : ℕ, a < 2 ^ cm → a * N < 2 ^ bits := fun a ha => by
    have : a * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
    omega
  have hbnd1 : ∀ a : ℕ, a < 2 ^ cm → 1 + a * N < 2 ^ bits := fun a ha => by
    have : a * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N)
    omega
  -- apply dataEnc2_injective to the pair equation stated with the encoding function applied to the pairs
  have key : (fun r : Fin (2 ^ bits) × Fin (2 ^ bits) =>
        dataEnc2 wE wM bits numWin numExpWin (r.1 : Nat) (r.2 : Nat))
        (⟨p.1 * N, hbnd p.1 hp.1⟩, ⟨1 + p.2 * N, hbnd1 p.2 hp.2⟩)
      = (fun r : Fin (2 ^ bits) × Fin (2 ^ bits) =>
        dataEnc2 wE wM bits numWin numExpWin (r.1 : Nat) (r.2 : Nat))
        (⟨q.1 * N, hbnd q.1 hq.1⟩, ⟨1 + q.2 * N, hbnd1 q.2 hq.2⟩) := hpq
  have hpair := dataEnc2_injective wE wM bits numWin numExpWin hbits key
  have h1 : p.1 * N = q.1 * N := congrArg Fin.val (congrArg Prod.fst hpair)
  have h2 : 1 + p.2 * N = 1 + q.2 * N := congrArg Fin.val (congrArg Prod.snd hpair)
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hN h1) (Nat.eq_of_mul_eq_mul_right hN (by omega))

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.pairIndex_injOn

/-! ### Round 53 — the reusable GENERIC arbitrary-target prep lift + the concrete `dataEnc2` target set.
    (Reviewer's step 1 + step 2.)  These reduce the data-prep circuit to a single window-bijecting gate. -/

/-- **★★ Round 53 Deliverable 1 — the GENERIC arbitrary-target prep lift** (generalizes
    `RunwayPrepCore.uc_eval_gate_on_hOutput`, dropping the coset-window collapse).  If a gate `g`'s basis
    permutation `gateToPerm g` bijects the H-window `hWindow rest p` (the support of `npar_H p`) onto ANY target
    Finset `T`, then applying `uc_eval (toUCom g)` to the `npar_H p` output yields the uniform superposition over
    `T`.  Reuses `npar_H_sum_over_hWindow`, `uc_eval_basis_agree`, and the `Finset.sum_bij` reindex — no
    `cosetState`.  This is the reusable engine a data-prep circuit plugs into. -/
theorem uc_eval_gate_on_hOutput_to_basisSum (g : FormalRV.Framework.Gate) (p rest : Nat) (hp : 0 < p)
    (hwt : FormalRV.BQAlgo.Gate.WellTyped (p + rest) g)
    (T : Finset (Fin (2 ^ (p + rest))))
    (hbij : Set.BijOn (gateToPerm g (p + rest) hwt) (↑(hWindow rest p)) (↑T)) :
    uc_eval (FormalRV.BQAlgo.Gate.toUCom (p + rest) g)
        * (uc_eval (FormalRV.Framework.BaseUCom.npar_H p : FormalRV.Framework.BaseUCom (p + rest))
            * basis0 (p + rest))
      = ((1 : ℂ) / Real.sqrt (2 ^ p : ℝ)) •
          ∑ t ∈ T, basis_vector (2 ^ (p + rest)) (t : Nat) := by
  set σ := gateToPerm g (p + rest) hwt with hσ
  rw [npar_H_sum_over_hWindow p rest hp, Matrix.mul_smul, Matrix.mul_sum]
  have hstep : ∀ v ∈ hWindow rest p,
      uc_eval (FormalRV.BQAlgo.Gate.toUCom (p + rest) g)
          * basis_vector (2 ^ (p + rest)) (v : Nat)
        = basis_vector (2 ^ (p + rest)) ((σ v : Fin _) : Nat) :=
    fun v _ => uc_eval_basis_agree g (p + rest) hwt v
  rw [Finset.sum_congr rfl hstep]
  congr 1
  refine Finset.sum_bij (fun v _ => σ v) ?_ ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_coe.mp (hbij.1 (Finset.mem_coe.mpr hv))
  · intro v _ w _ h
    exact σ.injective h
  · intro w hw
    obtain ⟨v, hv, hvw⟩ := hbij.2.2 (Finset.mem_coe.mpr hw)
    exact ⟨v, Finset.mem_coe.mp hv, hvw⟩
  · intro v _
    rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.uc_eval_gate_on_hOutput_to_basisSum

/-- **★ Round 53 Deliverable 2 — the concrete DATA-prep target set.**  The image of the pair-index placement:
    `{ dataEnc2 … (ja·N) (1+jy·N) : ja, jy < 2^cm }` — the exact set of computational-basis indices the data band
    is supported on. -/
noncomputable def twoCosetDataTargetSet (wE wM bits numWin numExpWin N cm : Nat) :
    Finset (Fin (2 ^ eBaseDefault wE wM bits numWin)) :=
  (Finset.range (2 ^ cm) ×ˢ Finset.range (2 ^ cm)).image
    (fun p => dataEnc2 wE wM bits numWin numExpWin (p.1 * N) (1 + p.2 * N))

/-- **★ Round 53 Deliverable 2 — the target set has cardinality `2^(2·cm)`** (via `pairIndex_injOn`) — exactly the
    count a window-bijecting permutation gate `Set.BijOn`s the `2^(2·cm)`-element H-window onto. -/
theorem twoCosetDataTargetSet_card (wE wM bits numWin numExpWin N cm : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    (twoCosetDataTargetSet wE wM bits numWin numExpWin N cm).card = 2 ^ (2 * cm) := by
  unfold twoCosetDataTargetSet
  rw [Finset.card_image_of_injOn (pairIndex_injOn wE wM bits numWin numExpWin N cm hbits hN hfit1)]
  simp only [Finset.card_product, Finset.card_range]
  rw [← pow_add]
  congr 1
  omega

/-- **★★ Round 53 Deliverable 2 — the two-coset data band IS the uniform superposition over the target set.**
    `dataBandStateTwo … 0 1 0 id = (1/√2^(2·cm)) • ∑_{t ∈ twoCosetDataTargetSet} |t⟩` — EXACTLY the shape the
    generic prep lift `uc_eval_gate_on_hOutput_to_basisSum` produces at `p = 2·cm`.  So a data-prep circuit is
    reduced to a single gate whose `gateToPerm` bijects the H-window onto `twoCosetDataTargetSet`.  Combines
    `dataBandStateTwo_eq_pairIndex_sum` (reindex to `range × range`) with `Finset.sum_image` (injective placement)
    and the amplitude fold `(1/√2^cm)·(1/√2^cm) = 1/√2^(2·cm)`. -/
theorem dataBandStateTwo_eq_targetSet_uniform (wE wM bits numWin numExpWin N cm : Nat)
    (hbits : numWin * wM = bits) (hN : 0 < N)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v)
      = ((1 : ℂ) / Real.sqrt (2 ^ (2 * cm) : ℝ)) •
          ∑ t ∈ twoCosetDataTargetSet wE wM bits numWin numExpWin N cm,
            basis_vector (2 ^ eBaseDefault wE wM bits numWin) (t : Nat) := by
  have hCC : ((1 / Real.sqrt (2 ^ cm : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ cm : ℝ) : ℝ) : ℂ)
      = (1 : ℂ) / Real.sqrt (2 ^ (2 * cm) : ℝ) := by
    rw [← Complex.ofReal_mul]
    have h1 : (1 / Real.sqrt (2 ^ cm : ℝ)) * (1 / Real.sqrt (2 ^ cm : ℝ)) = 1 / (2 ^ cm : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
    have h2 : Real.sqrt (2 ^ (2 * cm) : ℝ) = (2 ^ cm : ℝ) := by
      rw [show (2 : ℝ) ^ (2 * cm) = ((2 : ℝ) ^ cm) ^ 2 by rw [← pow_mul]; congr 1; omega]
      exact Real.sqrt_sq (by positivity)
    rw [h1, h2, Complex.ofReal_div, Complex.ofReal_one]
  rw [dataBandStateTwo_eq_pairIndex_sum wE wM bits numWin numExpWin N cm hN hfit0 hfit1, twoCosetDataTargetSet,
      Finset.sum_image (fun p hp q hq h =>
        pairIndex_injOn wE wM bits numWin numExpWin N cm hbits hN hfit1
          (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq) h),
      Finset.sum_product, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun ja _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun jy _ => ?_)
  rw [smul_smul, hCC]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_eq_targetSet_uniform

/-- **★★ Round 54 — the permState reindex engine (the layout-weld half).**  `permState σ` of a uniform basis-sum
    over a source set `S` reindexes it by `σ.symm`: if `σ.symm` bijects `S` onto a target set `T`, the result is
    the uniform basis-sum over `T`.  This is the state-level LAYOUT PLACEMENT: a coset state prepared on one basis
    layout (`S`) is carried onto another (`T`) by the BASIS permutation `σ` — the paper-faithful route (the coset
    math lives in the source state; `σ` is only the placement).  (`σ` here is a general basis permutation; whether
    it is a wire permutation / syntactic gate is a separate question, not asserted.)  Self-contained (`permState`
    pull-back + `basis_vector` support + `Finset.sum_bij`); no new Born algebra. -/
theorem permState_uniform_basisSum_reindex {D : Nat} (c : ℂ) (σ : Equiv.Perm (Fin (2 ^ D)))
    (S T : Finset (Fin (2 ^ D))) (hbij : Set.BijOn (⇑σ.symm) (↑S) (↑T)) :
    permState σ (c • ∑ s ∈ S, basis_vector (2 ^ D) (s : Nat))
      = c • ∑ t ∈ T, basis_vector (2 ^ D) (t : Nat) := by
  funext i z
  obtain rfl : z = 0 := Subsingleton.elim z 0
  show (c • ∑ s ∈ S, basis_vector (2 ^ D) (s : Nat)) (σ i) 0
      = (c • ∑ t ∈ T, basis_vector (2 ^ D) (t : Nat)) i 0
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_bij (fun s _ => σ.symm s) ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_coe.mp (hbij.1 (Finset.mem_coe.mpr hs))
  · intro s _ s' _ h
    exact σ.symm.injective h
  · intro t ht
    obtain ⟨s, hs, hst⟩ := hbij.2.2 (Finset.mem_coe.mpr ht)
    exact ⟨s, Finset.mem_coe.mp hs, hst⟩
  · intro s _
    show FormalRV.Framework.basis_vector (2 ^ D) (s : Nat) (σ i) 0
        = FormalRV.Framework.basis_vector (2 ^ D) ((σ.symm s : Fin _) : Nat) i 0
    rw [FormalRV.Framework.basis_vector_apply, FormalRV.Framework.basis_vector_apply]
    congr 1
    apply propext
    constructor
    · intro h; have hh : σ i = s := Fin.ext h; rw [← hh, σ.symm_apply_apply]
    · intro h; have hh : i = σ.symm s := Fin.ext h; rw [hh, σ.apply_symm_apply]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.permState_uniform_basisSum_reindex

/-! ### Round 55 — the CONCRETE layout state weld (reviewer Goals A + B).  `dataBandStateTwo … 0 1 0 id` is a
    layout PERMUTATION of an ordinary CONTIGUOUS two-coset state — the coset math lives in the contiguous source
    (accumulator residue-0 value `ja·N` in the low `bits`, multiplicand residue-1 value `1+jy·N` in the next
    `bits`), and `dataLayoutPerm` is only the placement into the `expMulInputAccOf` footprint. -/

/-- **★ Round 55 — the contiguous two-coset SOURCE set** `{ (ja·N) + (1+jy·N)·2^bits : ja,jy < 2^cm }` (accumulator
    coset in the low `bits`, multiplicand coset in the next `bits`, clean above). -/
noncomputable def contigTwoCosetSourceSet (wE wM bits numWin N cm : Nat) :
    Finset (Fin (2 ^ eBaseDefault wE wM bits numWin)) :=
  (Finset.range (2 ^ cm) ×ˢ Finset.range (2 ^ cm)).image
    (fun p => (⟨(p.1 * N + (1 + p.2 * N) * 2 ^ bits) % 2 ^ eBaseDefault wE wM bits numWin,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ eBaseDefault wE wM bits numWin)))

/-- The uniform superposition over the contiguous two-coset source (the ordinary coset state, in contiguous
    layout — `cosetStatePrep`-preparable). -/
noncomputable def contigTwoCosetUniformState (wE wM bits numWin N cm : Nat) :
    Matrix (Fin (2 ^ eBaseDefault wE wM bits numWin)) (Fin 1) ℂ :=
  ((1 : ℂ) / Real.sqrt (2 ^ (2 * cm) : ℝ)) •
    ∑ s ∈ contigTwoCosetSourceSet wE wM bits numWin N cm,
      basis_vector (2 ^ eBaseDefault wE wM bits numWin) (s : Nat)

/-- **★ Round 55 — the contiguous placement is INJECTIVE on `[0,2^cm)²`** (via `%`/`/` by `2^bits`), so its image
    has cardinality `2^(2·cm)` = the target count. -/
theorem contigTwoCosetSource_injOn (wE wM bits numWin N cm : Nat) (hN : 0 < N)
    (hbe : 2 * bits ≤ eBaseDefault wE wM bits numWin)
    (_hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    Set.InjOn (fun p : ℕ × ℕ => (⟨(p.1 * N + (1 + p.2 * N) * 2 ^ bits) % 2 ^ eBaseDefault wE wM bits numWin,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ eBaseDefault wE wM bits numWin)))
      (↑(Finset.range (2 ^ cm) ×ˢ Finset.range (2 ^ cm))) := by
  intro p hp q hq hpq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp hq
  have hja : ∀ a : ℕ, a < 2 ^ cm → a * N < 2 ^ bits := fun a ha => by
    have : a * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N); omega
  have hjy : ∀ a : ℕ, a < 2 ^ cm → 1 + a * N < 2 ^ bits := fun a ha => by
    have : a * N ≤ (2 ^ cm - 1) * N := Nat.mul_le_mul (by omega) (le_refl N); omega
  have hlt : ∀ a b : ℕ, a < 2 ^ cm → b < 2 ^ cm →
      a * N + (1 + b * N) * 2 ^ bits < 2 ^ eBaseDefault wE wM bits numWin := by
    intro a b ha hb
    have hkey : a * N + (1 + b * N) * 2 ^ bits < 2 ^ bits * 2 ^ bits :=
      lt_of_lt_of_le (Nat.add_lt_add_right (hja a ha) ((1 + b * N) * 2 ^ bits))
        (by rw [show 2 ^ bits + (1 + b * N) * 2 ^ bits = (1 + b * N + 1) * 2 ^ bits by ring]
            exact Nat.mul_le_mul (by have := hjy b hb; omega) (le_refl _))
    have hpow : (2 ^ bits * 2 ^ bits : ℕ) = 2 ^ (2 * bits) := by rw [← pow_add]; congr 1; omega
    calc a * N + (1 + b * N) * 2 ^ bits < 2 ^ bits * 2 ^ bits := hkey
      _ = 2 ^ (2 * bits) := hpow
      _ ≤ 2 ^ eBaseDefault wE wM bits numWin := Nat.pow_le_pow_right (by norm_num) hbe
  have hval : p.1 * N + (1 + p.2 * N) * 2 ^ bits = q.1 * N + (1 + q.2 * N) * 2 ^ bits := by
    have hc := congrArg Fin.val hpq
    simp only at hc
    rwa [Nat.mod_eq_of_lt (hlt p.1 p.2 hp.1 hp.2), Nat.mod_eq_of_lt (hlt q.1 q.2 hq.1 hq.2)] at hc
  have h1 : p.1 * N = q.1 * N := by
    have hmp : (p.1 * N + (1 + p.2 * N) * 2 ^ bits) % 2 ^ bits = p.1 * N := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hja p.1 hp.1)]
    have hmq : (q.1 * N + (1 + q.2 * N) * 2 ^ bits) % 2 ^ bits = q.1 * N := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hja q.1 hq.1)]
    rw [← hmp, ← hmq, hval]
  have h2 : 1 + p.2 * N = 1 + q.2 * N := by
    have hdp : (p.1 * N + (1 + p.2 * N) * 2 ^ bits) / 2 ^ bits = 1 + p.2 * N := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos bits), Nat.div_eq_of_lt (hja p.1 hp.1), Nat.zero_add]
    have hdq : (q.1 * N + (1 + q.2 * N) * 2 ^ bits) / 2 ^ bits = 1 + q.2 * N := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos bits), Nat.div_eq_of_lt (hja q.1 hq.1), Nat.zero_add]
    rw [← hdp, ← hdq, hval]
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hN h1) (Nat.eq_of_mul_eq_mul_right hN (by omega))

theorem contigTwoCosetSourceSet_card (wE wM bits numWin N cm : Nat) (hN : 0 < N)
    (hbe : 2 * bits ≤ eBaseDefault wE wM bits numWin)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    (contigTwoCosetSourceSet wE wM bits numWin N cm).card = 2 ^ (2 * cm) := by
  unfold contigTwoCosetSourceSet
  rw [Finset.card_image_of_injOn (contigTwoCosetSource_injOn wE wM bits numWin N cm hN hbe hfit0 hfit1)]
  simp only [Finset.card_product, Finset.card_range]
  rw [← pow_add]; congr 1; omega

/-- **★ Round 55 — the layout permutation** (an arbitrary card-matched bijection extended to a full permutation;
    only its `Set.BijOn source → target` property is load-bearing, à la `RunwayPrepCore.σ_k`). -/
noncomputable def dataLayoutEquiv (wE wM bits numWin numExpWin N cm : Nat) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hbe : 2 * bits ≤ eBaseDefault wE wM bits numWin)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    {s // s ∈ contigTwoCosetSourceSet wE wM bits numWin N cm}
      ≃ {t // t ∈ twoCosetDataTargetSet wE wM bits numWin numExpWin N cm} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe,
        contigTwoCosetSourceSet_card wE wM bits numWin N cm hN hbe hfit0 hfit1,
        twoCosetDataTargetSet_card wE wM bits numWin numExpWin N cm hbits hN hfit1])

noncomputable def dataLayoutPerm (wE wM bits numWin numExpWin N cm : Nat) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hbe : 2 * bits ≤ eBaseDefault wE wM bits numWin)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    Equiv.Perm (Fin (2 ^ eBaseDefault wE wM bits numWin)) :=
  (Equiv.extendSubtype (dataLayoutEquiv wE wM bits numWin numExpWin N cm hbits hN hbe hfit0 hfit1)).symm

theorem dataLayoutPerm_symm_bijOn (wE wM bits numWin numExpWin N cm : Nat) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hbe : 2 * bits ≤ eBaseDefault wE wM bits numWin)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    Set.BijOn (dataLayoutPerm wE wM bits numWin numExpWin N cm hbits hN hbe hfit0 hfit1).symm
      (↑(contigTwoCosetSourceSet wE wM bits numWin N cm))
      (↑(twoCosetDataTargetSet wE wM bits numWin numExpWin N cm)) := by
  simp only [dataLayoutPerm, Equiv.symm_symm]
  set f := dataLayoutEquiv wE wM bits numWin numExpWin N cm hbits hN hbe hfit0 hfit1 with hf
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact Finset.mem_coe.mpr (Equiv.extendSubtype_mem f s (Finset.mem_coe.mp hs))
  · exact (Equiv.extendSubtype f).injective.injOn
  · intro w hw
    have himg_sub : (contigTwoCosetSourceSet wE wM bits numWin N cm).image (Equiv.extendSubtype f)
        ⊆ twoCosetDataTargetSet wE wM bits numWin numExpWin N cm := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      exact Equiv.extendSubtype_mem f v hv
    have hcard : ((contigTwoCosetSourceSet wE wM bits numWin N cm).image (Equiv.extendSubtype f)).card
        = (twoCosetDataTargetSet wE wM bits numWin numExpWin N cm).card := by
      rw [Finset.card_image_of_injective _ (Equiv.extendSubtype f).injective,
          contigTwoCosetSourceSet_card wE wM bits numWin N cm hN hbe hfit0 hfit1,
          twoCosetDataTargetSet_card wE wM bits numWin numExpWin N cm hbits hN hfit1]
    have heq : (contigTwoCosetSourceSet wE wM bits numWin N cm).image (Equiv.extendSubtype f)
        = twoCosetDataTargetSet wE wM bits numWin numExpWin N cm :=
      Finset.eq_of_subset_of_card_le himg_sub (le_of_eq hcard.symm)
    have hwimg : w ∈ (contigTwoCosetSourceSet wE wM bits numWin N cm).image (Equiv.extendSubtype f) := by
      rw [heq]; exact Finset.mem_coe.mp hw
    rw [Finset.mem_image] at hwimg
    obtain ⟨v, hv, hvw⟩ := hwimg
    exact ⟨v, Finset.mem_coe.mpr hv, hvw⟩

/-- **★★★ Round 55 HEADLINE (reviewer Goal B) — the CONCRETE layout state weld.**  `dataBandStateTwo … 0 1 0 id`
    IS the layout permutation `dataLayoutPerm` applied to the ordinary contiguous two-coset uniform state.  This
    cleanly SEPARATES coset preparation (the contiguous source, `cosetStatePrep`-preparable) from footprint
    PLACEMENT (`dataLayoutPerm`), the paper-faithful route (GE2021 §2 / Zalka coset rep).  Proof: `permState`
    reindex engine (`permState_uniform_basisSum_reindex` fed the `source → target` bijection) + the uniform-target
    form of the data band (`dataBandStateTwo_eq_targetSet_uniform`). -/
theorem dataBandStateTwo_layout_weld (wE wM bits numWin numExpWin N cm : Nat) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hbe : 2 * bits ≤ eBaseDefault wE wM bits numWin)
    (hfit0 : (2 ^ cm - 1) * N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * N < 2 ^ bits) :
    permState (dataLayoutPerm wE wM bits numWin numExpWin N cm hbits hN hbe hfit0 hfit1)
        (contigTwoCosetUniformState wE wM bits numWin N cm)
      = dataBandStateTwo wE wM bits numWin numExpWin N cm 0 1 0 (fun v => v) := by
  rw [contigTwoCosetUniformState,
      permState_uniform_basisSum_reindex ((1 : ℂ) / Real.sqrt (2 ^ (2 * cm) : ℝ))
        (dataLayoutPerm wE wM bits numWin numExpWin N cm hbits hN hbe hfit0 hfit1)
        (contigTwoCosetSourceSet wE wM bits numWin N cm)
        (twoCosetDataTargetSet wE wM bits numWin numExpWin N cm)
        (dataLayoutPerm_symm_bijOn wE wM bits numWin numExpWin N cm hbits hN hbe hfit0 hfit1)]
  exact (dataBandStateTwo_eq_targetSet_uniform wE wM bits numWin numExpWin N cm hbits hN hfit0 hfit1).symm

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.dataBandStateTwo_layout_weld

/-- **★★★ Round 56 — the exact-window EH input, factored as (exponent-Hadamard circuit) applied to
    (PLACEMENT of an ORDINARY contiguous two-coset state) ⊗ |0…0⟩.**  Composes R51's exponent-placement
    factorization with R55's layout weld: the R48 capstone's literal physical input `foldIdealState …
    (cFlat wE (ℓ/wE) (ehInput ℓ m)) 0` equals `uc_eval (expPlacementPrep …) · kron_vec (permState dataLayoutPerm
    contigTwoCosetUniformState) (basis0 …)`.  The exponent register is a REAL Hadamard circuit on `|0…0⟩`; the
    data register is now the PLACEMENT (`permState dataLayoutPerm`, a basis permutation — see honesty note) of the
    ordinary contiguous two-coset uniform state (`cosetStatePrep`-preparable).  This is the semantic-level prep
    assembly; the only non-`uc_eval` piece remaining is a syntactic gate for `dataLayoutPerm` (+ the contiguous
    source prep). -/
theorem foldIdealState_ehInput_exactWindow_eq_expPlacement_layout
    (S : EHWeldSetting) (wE wM bits numWin cm : Nat) (hbits : numWin * wM = bits) (hN : 0 < S.N)
    (hbe : 2 * bits ≤ eBaseDefault wE wM bits numWin)
    (hfit0 : (2 ^ cm - 1) * S.N < 2 ^ bits) (hfit1 : 1 + (2 ^ cm - 1) * S.N < 2 ^ bits)
    (hd1 : wE ∣ (S.ℓ + S.m)) (hd2 : wE ∣ S.ℓ) :
    foldIdealState wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE) S.N cm
        (mixedSchedule S.g S.y_inv wE (S.ℓ / wE)) (cFlat wE (S.ℓ / wE) (ehInput S.ℓ S.m)) 0
      = uc_eval (expPlacementPrep wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE))
          * kron_vec
              (permState
                (dataLayoutPerm wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE) S.N cm hbits hN hbe hfit0 hfit1)
                (contigTwoCosetUniformState wE wM bits numWin S.N cm))
              (basis0 (((S.ℓ + S.m) / wE + S.ℓ / wE) * wE)) := by
  rw [foldIdealState_ehInput_exactWindow_eq_expPlacement_prep S wE wM bits numWin cm hd1 hd2,
      ← dataBandStateTwo_layout_weld wE wM bits numWin ((S.ℓ + S.m) / wE + S.ℓ / wE) S.N cm
        hbits hN hbe hfit0 hfit1]

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess.foldIdealState_ehInput_exactWindow_eq_expPlacement_layout

/-! ### Round 55/56 — status after the layout state weld (`dataBandStateTwo_layout_weld`, reviewer Goal A+B DONE).
    The paper-faithful factorization is a THEOREM: `dataBandStateTwo … 0 1 0 id = permState dataLayoutPerm
    contigTwoCosetUniformState`, cleanly separating coset preparation (the contiguous ordinary two-coset source)
    from footprint PLACEMENT (`dataLayoutPerm`).

    ★ HONESTY (reviewer P1): `dataLayoutPerm` is currently an ARBITRARY basis permutation from
    `Fintype.equivOfCardEq` / `Equiv.extendSubtype` — its ONLY proved property is the `Set.BijOn source → target`
    that the weld needs.  It is NOT a proved wire permutation / SWAP network, and NOTHING here proves it is
    ancilla-free or gives a syntactic-gate realization; do NOT resource-count it.  (Realizing it ancilla-free
    would require REDEFINING it as a specific WIRE permutation and proving the index theorem
    `dataLayoutPerm.symm (contigIdx ja jy) = dataEnc2 … (ja·N)(1+jy·N)` — a bit-level construction, currently
    unproven.  A single arbitrary-permutation `permGate` over the tight `eBaseDefault` footprint would need `reg`
    = all wires and hence empty `anc`, violating `permGate`'s `reg.length ≤ anc.length+1`; that is precisely why
    the specific wire permutation, or a scratch-extended prep, is required.)

    REMAINING (reviewer Goal C, gate-level prep): `uc_eval twoCosetDataPrep · basis0 = dataBandStateTwo …` by
    (i) preparing `contigTwoCosetUniformState` from `|0…0⟩` (reuse `RunwayPrepCore.cosetStatePrep`, with a
    layout-scaling reconciliation: `cosetStatePrep` outputs the coset VALUE in the top bits scaled by `prepScale`,
    vs the contiguous low-bits `ja·N + (1+jy·N)·2^bits` layout), and (ii) the syntactic wire-permutation gate for
    `dataLayoutPerm` (the index theorem above).  Coset prep is theoretically standard + negligible (GE2021 main.tex
    l.1007); the resource-counted object is the windowed lookup-add modexp core, not this placement. -/

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldSuccess
