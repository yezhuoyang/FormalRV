/-
  FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal — Task 4C step E: thin Audit wrapper connecting the
  SYNTACTIC EH oracle (the actual `twoRegWindowedModexpLadder`) through the two-register QFT to the compact
  QFT/probability consumer (the `fiberCtrl` target-fibre sum).

  Composes two proven Shor theorems, nothing new:
    • `twoRegWindowedModexpLadder_on_fullMulInputState` (the ladder maps `|mulInputOf 1⟩`-superposition to the
      EH group-element superposition `ehModexpGroupTarget g y_inv N`);
    • `prob_partial_meas_twoRegFullMulInput` (the QFT-measured control Born marginal of that full-footprint
      state is the `fiberCtrl` fibre sum, at data width `foot = modNMulFoot …`).

  Scope: the width-`bits` reindex is now CLOSED — `…_eq_compact_marginal` and
  `…_composedCircuit_eq_compact_marginal` give the marginal EQUAL to the compact width-`bits`
  `twoRegQFTMeasState a b bits c (ehModexpGroupTarget g y_inv N)`.  STILL OPEN (separate, larger targets):
  the analytic `GoodGroupFibreSumBound` (mod-`r` Lemma 7, needed for unconditional EH success) and the weld to
  the optimized GE2021 nested exponent-window/coset/runway resource circuit (this is the flat
  windowed-multiplier ladder, NOT that resource circuit).
-/
import FormalRV.Shor.TwoRegFullMulInputState
import FormalRV.Shor.TwoRegFullMulInputMarginal
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT fiberCtrl twoRegQFTMeasState)
open FormalRV.Shor.TwoRegWindowedModexpLadder (twoRegWindowedModexpLadder)
open FormalRV.Shor.TwoRegFullMulInputState
  (twoRegFullMulInputState twoRegWindowedModexpLadder_on_fullMulInputState)
open FormalRV.Shor.TwoRegFullMulInputMarginal
  (footTargetIdx prob_partial_meas_twoRegFullMulInput prob_partial_meas_twoRegFullMulInput_eq_compact
   ladderThenQFT prob_partial_meas_ladderThenQFT_eq_compact)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)

/-- **Syntactic EH oracle → QFT → control Born marginal (full footprint).**  Running the actual
    `twoRegWindowedModexpLadder` on the all-ones footprint superposition, then the two-register QFT, gives a
    control Born probability equal to the EH target-fibre sum `∑_i ‖fiberCtrl … i‖²` (with target
    `ehModexpGroupTarget g y_inv N = (g^x · y_inv^y) % N`), at data width `foot`.  Pure composition of the
    ladder linearity lift and the full-footprint marginal — no new content. -/
theorem ehFaithfulModexp_fullFootprint_control_marginal
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (ha : 0 < a) (hb : 0 < b) (c : ℕ → ℕ → ℂ)
    (hw : 0 < w) (hbits : numWin * w = bits) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b (modNMulFoot w bits numWin))
          * (uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
              * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1)))
      = ∑ i : Fin (2 ^ modNMulFoot w bits numWin),
          Complex.normSq
            (fiberCtrl a b (modNMulFoot w bits numWin) c
              (fun x y => footTargetIdx w bits numWin (ehModexpGroupTarget g y_inv N x y)) i
              (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [twoRegWindowedModexpLadder_on_fullMulInputState w bits N numWin g ginv y_inv y_inv_inv a b c
        hw hbits hN1 hN2 hg hyi]
  exact prob_partial_meas_twoRegFullMulInput w bits N numWin a b ha hb c
    (ehModexpGroupTarget g y_inv N) j k hj hk

/-- **EH group target is a residue `< 2^bits`** (from `1<N`, `2*N ≤ 2^bits`). -/
theorem ehModexpGroupTarget_lt (g y_inv N bits : Nat) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (x y : ℕ) : ehModexpGroupTarget g y_inv N x y < 2 ^ bits := by
  unfold ehModexpGroupTarget
  have h := Nat.mod_lt (g ^ x * y_inv ^ y) (show 0 < N by omega)
  omega

/-- **Width-`bits` EH oracle Born marginal (compact target).**  Running the actual
    `twoRegWindowedModexpLadder` on the all-ones footprint, then `liftedTwoRegQFT`, gives the SAME control
    Born probability as the compact `twoRegQFTMeasState a b bits c (ehModexpGroupTarget g y_inv N)` — the
    width-`bits` group target used by `EkeraHastadFaithfulOracleWeld`.  Composes the ladder linearity lift
    with the full-footprint↔compact marginal equivalence; the residue bound comes from `1<N`, `2N≤2^bits`. -/
theorem ehFaithfulModexp_fullFootprint_eq_compact_marginal
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hbits : numWin * w = bits) (c : ℕ → ℕ → ℂ)
    (hw : 0 < w) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b (modNMulFoot w bits numWin))
          * (uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
              * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1)))
      = prob_partial_meas
          (basis_vector (2 ^ (a + b))
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
          (twoRegQFTMeasState a b bits c (ehModexpGroupTarget g y_inv N)) := by
  rw [twoRegWindowedModexpLadder_on_fullMulInputState w bits N numWin g ginv y_inv y_inv_inv a b c
        hw hbits hN1 hN2 hg hyi]
  exact prob_partial_meas_twoRegFullMulInput_eq_compact w bits N numWin a b ha hb hbits c
    (ehModexpGroupTarget g y_inv N) (fun x y => ehModexpGroupTarget_lt g y_inv N bits hN1 hN2 x y)
    j k hj hk

/-- **Single composed-circuit EH oracle Born marginal (compact target).**  The SINGLE syntactic object
    `ladderThenQFT` (modular-exponentiation ladder then lifted QFT) applied to the all-ones footprint has
    control Born probability equal to the compact width-`bits` `twoRegQFTMeasState` at the EH group target
    `ehModexpGroupTarget g y_inv N`.  Thin re-export of `prob_partial_meas_ladderThenQFT_eq_compact`. -/
theorem ehFaithfulModexp_composedCircuit_eq_compact_marginal
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hbits : numWin * w = bits) (c : ℕ → ℕ → ℂ)
    (hw : 0 < w) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (ladderThenQFT w bits N numWin g ginv y_inv y_inv_inv a b)
          * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1))
      = prob_partial_meas
          (basis_vector (2 ^ (a + b))
            (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
          (twoRegQFTMeasState a b bits c (ehModexpGroupTarget g y_inv N)) :=
  prob_partial_meas_ladderThenQFT_eq_compact w bits N numWin g ginv y_inv y_inv_inv a b ha hb hbits c
    hw hN1 hN2 hg hyi j k hj hk

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal.ehFaithfulModexp_fullFootprint_control_marginal
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal.ehFaithfulModexp_fullFootprint_eq_compact_marginal
#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal.ehFaithfulModexp_composedCircuit_eq_compact_marginal

end FormalRV.Audit.GidneyEkera2021.EHFullFootprintMarginal
