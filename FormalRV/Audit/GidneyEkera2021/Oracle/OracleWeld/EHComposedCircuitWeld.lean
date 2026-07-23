/-
  FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld — wire the SYNTACTIC composed circuit
  `ladderThenQFT` into the existing GE2021 EH semantic ledger (`groupFibreSum` / `groupGoodMeasProb` /
  `GoodGroupFibreSumBound`).  Thin wrappers only — no new probability/QFT machinery.

  For an `EHWeldSetting S` with the GE2021 instantiation `a = ℓ+m`, `b = ℓ`, `c = ehInput ℓ m`,
  `tgt = ehModexpGroupTarget g y_inv N`:

    • `ehComposedCircuit_control_marginal_eq_groupFibreSum` — the control Born probability of the ACTUAL
      composed circuit (`ladderThenQFT` on the all-ones footprint) equals the ledger's `groupFibreSum S j k`.
    • `ehComposedCircuit_per_run_ge_eighth_of_sumBound` — CONDITIONAL on `GoodGroupFibreSumBound S`, the sum
      over good outcomes of the composed-circuit measurement probabilities is `≥ 1/8` (composition with
      `faithfulEH_group_per_run_ge_eighth_of_sumBound`).

  HONEST status (must be stated): the syntactic oracle+QFT marginal is now WELDED to the group-fibre ledger,
  but (1) UNCONDITIONAL EH success still waits on the analytic `GoodGroupFibreSumBound` (mod-`r` Lemma 7,
  OPEN), and (2) this is the FLAT windowed-multiplier ladder — NOT the optimized GE2021 nested
  exponent-window/coset/runway resource circuit, so it is NOT welded to the GE2021 resource count.

  The windowed multiplier needs target headroom `2*N ≤ 2^bits` (one bit beyond `EHWeldSetting.h_bits`,
  which only gives `N ≤ 2^bits`); carried as an explicit hypothesis `hN2`.
-/
import FormalRV.Audit.GidneyEkera2021.Oracle.Babbush.EHFullFootprintMarginal
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.QFT.TwoRegisterQFT (prob_partial_meas_twoRegQFTMeasState)
open FormalRV.Shor.TwoRegFullMulInputState (twoRegFullMulInputState)
open FormalRV.Shor.TwoRegFullMulInputMarginal (ladderThenQFT)
open FormalRV.Shor.EkeraHastad.EkeraHastadCircuit (ehInput)
open FormalRV.Shor.EkeraHastad.EkeraEndToEnd (goodOutcomes kPair)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
  (EHWeldSetting groupFibreSum groupGoodMeasProb ehModexpGroupTarget GoodGroupFibreSumBound
   faithfulEH_group_per_run_ge_eighth_of_sumBound mem_goodOutcomes_lt kPair_lt_of_mem_goodOutcomes
   EHNoWrap GroupDominatesEhProb GoodGroupFibreSumBound_of_domination)
open FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal
  (ehFaithfulModexp_composedCircuit_eq_compact_marginal)

/-- **Task 3 — semantic weld.**  The control Born probability of the ACTUAL composed syntactic circuit
    `ladderThenQFT` (modexp ladder ; lifted QFT) on the all-ones footprint equals the GE2021 ledger's
    `groupFibreSum S j k`.  Composes the composed-circuit↔compact equivalence with the existing fibre
    formula `prob_partial_meas_twoRegQFTMeasState` (whose value IS `groupFibreSum` by definition). -/
theorem ehComposedCircuit_control_marginal_eq_groupFibreSum
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : Nat)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (j k : ℕ) (hj : j < 2 ^ (S.ℓ + S.m)) (hk : k < 2 ^ S.ℓ) :
    prob_partial_meas
        (basis_vector (2 ^ (S.ℓ + S.m + S.ℓ))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ (S.ℓ + S.m))) (⟨k, hk⟩ : Fin (2 ^ S.ℓ))).val)
        (uc_eval (ladderThenQFT w S.bits S.N numWin S.g ginv S.y_inv y_inv_inv (S.ℓ + S.m) S.ℓ)
          * twoRegFullMulInputState w S.bits S.N numWin (S.ℓ + S.m) S.ℓ (ehInput S.ℓ S.m) (fun _ _ => 1))
      = groupFibreSum S j k hj hk := by
  have ha : 0 < S.ℓ + S.m := by have := S.h_ℓ; omega
  have hb : 0 < S.ℓ := by have := S.h_ℓ; omega
  refine (ehFaithfulModexp_composedCircuit_eq_compact_marginal w S.bits S.N numWin S.g ginv S.y_inv
    y_inv_inv (S.ℓ + S.m) S.ℓ ha hb hbits (ehInput S.ℓ S.m) hw S.h_N hN2 hg hyi j k hj hk).trans ?_
  exact prob_partial_meas_twoRegQFTMeasState (S.ℓ + S.m) S.ℓ S.bits ha hb (ehInput S.ℓ S.m)
    (ehModexpGroupTarget S.g S.y_inv S.N) j k hj hk

/-- The composed-circuit measurement probability at the good outcome `(j, kPair … j)` — the syntactic
    analogue of `groupGoodMeasProb`. -/
noncomputable def composedGoodMeasProb
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : Nat) (j : ℕ) : ℝ :=
  if hj : j ∈ goodOutcomes S.ℓ S.m S.d then
    prob_partial_meas
      (basis_vector (2 ^ (S.ℓ + S.m + S.ℓ))
        (kron_vec_combine (⟨j, mem_goodOutcomes_lt S.ℓ S.m S.d j hj⟩ : Fin (2 ^ (S.ℓ + S.m)))
          (⟨kPair S.ℓ S.m S.d j, kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj⟩ : Fin (2 ^ S.ℓ))).val)
      (uc_eval (ladderThenQFT w S.bits S.N numWin S.g ginv S.y_inv y_inv_inv (S.ℓ + S.m) S.ℓ)
        * twoRegFullMulInputState w S.bits S.N numWin (S.ℓ + S.m) S.ℓ (ehInput S.ℓ S.m) (fun _ _ => 1))
  else 0

/-- The composed-circuit good-outcome probability equals the ledger's `groupGoodMeasProb` (by the weld). -/
theorem composedGoodMeasProb_eq
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : Nat)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1) :
    composedGoodMeasProb S w numWin ginv y_inv_inv = groupGoodMeasProb S := by
  funext j
  unfold composedGoodMeasProb groupGoodMeasProb
  by_cases hj : j ∈ goodOutcomes S.ℓ S.m S.d
  · rw [dif_pos hj, dif_pos hj]
    exact ehComposedCircuit_control_marginal_eq_groupFibreSum S w numWin ginv y_inv_inv hw hbits hN2 hg hyi
      j (kPair S.ℓ S.m S.d j) (mem_goodOutcomes_lt S.ℓ S.m S.d j hj)
      (kPair_lt_of_mem_goodOutcomes S.ℓ S.m S.d j hj)
  · rw [dif_neg hj, dif_neg hj]

/-- **Task 4 — conditional per-run bound on the ACTUAL composed circuit.**  GIVEN the (open) analytic
    `GoodGroupFibreSumBound S`, the sum over good outcomes of the actual composed-circuit measurement
    probabilities is `≥ 1/8`.  Pure composition: rewrite each composed prob to the ledger's
    `groupGoodMeasProb` (the weld) and invoke `faithfulEH_group_per_run_ge_eighth_of_sumBound`.  NOT an
    unconditional GE2021 success claim — it still waits on `GoodGroupFibreSumBound`. -/
theorem ehComposedCircuit_per_run_ge_eighth_of_sumBound
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : Nat)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hsum : GoodGroupFibreSumBound S) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, composedGoodMeasProb S w numWin ginv y_inv_inv j := by
  rw [show (∑ j ∈ goodOutcomes S.ℓ S.m S.d, composedGoodMeasProb S w numWin ginv y_inv_inv j)
        = ∑ j ∈ goodOutcomes S.ℓ S.m S.d, groupGoodMeasProb S j from
      Finset.sum_congr rfl (fun j _ =>
        congrFun (composedGoodMeasProb_eq S w numWin ginv y_inv_inv hw hbits hN2 hg hyi) j)]
  exact faithfulEH_group_per_run_ge_eighth_of_sumBound S hsum

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld.ehComposedCircuit_control_marginal_eq_groupFibreSum
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld.composedGoodMeasProb_eq
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld.ehComposedCircuit_per_run_ge_eighth_of_sumBound

/-- **(NO-WRAP route) Actual composed circuit per-run `≥ 1/8` from the EH domination obligation.**
    Composes the syntactic-circuit per-run bound with the PROVEN reduction
    `GoodGroupFibreSumBound_of_domination`.  `GroupDominatesEhProb S` is the EH `T_e`-reindexing
    inequality, which holds under `EHNoWrap S` (the paper-faithful regime, reachable with GE2021's
    `ℓ = m − 20` — see `GE2021Params`); discharging `GroupDominatesEhProb` from `EHNoWrap` is now DONE
    (`EHNoWrapReindex.GroupDominatesEhProb_of_noWrap`, packaged for the composed circuit as
    `ehComposedCircuit_per_run_ge_eighth_of_noWrap`), so this per-run bound is NO-WRAP-CONDITIONAL (satisfied
    in the paper-faithful `ℓ = m − 20` regime), not unconditional. -/
theorem ehComposedCircuit_per_run_ge_eighth_of_domination
    (S : EHWeldSetting) (w numWin ginv y_inv_inv : Nat)
    (hw : 0 < w) (hbits : numWin * w = S.bits) (hN2 : 2 * S.N ≤ 2 ^ S.bits)
    (hg : S.g * ginv % S.N = 1) (hyi : S.y_inv * y_inv_inv % S.N = 1)
    (hdom : GroupDominatesEhProb S) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ goodOutcomes S.ℓ S.m S.d, composedGoodMeasProb S w numWin ginv y_inv_inv j :=
  ehComposedCircuit_per_run_ge_eighth_of_sumBound S w numWin ginv y_inv_inv hw hbits hN2 hg hyi
    (GoodGroupFibreSumBound_of_domination S hdom)

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld.ehComposedCircuit_per_run_ge_eighth_of_domination

end FormalRV.Audit.GidneyEkera2021.EHComposedCircuitWeld
