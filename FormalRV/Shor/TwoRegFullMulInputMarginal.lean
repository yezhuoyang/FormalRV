/-
  FormalRV.Shor.TwoRegFullMulInputMarginal — Task 4C step B: the control Born-marginal of the
  full-footprint QFT-measured state, via REDUCTION to the existing compact pipeline.

  Linchpin: `f_to_vec n f = basis_vector (2^n) (funbool_to_nat n f)` DEFINITIONALLY.  Hence the honest
  full-footprint state `twoRegFullMulInputState … tgt` IS the compact `twoRegOracleState a b foot c tgt'`
  at data width `foot = modNMulFoot …` with encoded target index `tgt' x y = funbool_to_nat foot
  (mulInputOf … (tgt x y))`.  So after `liftedTwoRegQFT a b foot` it IS `twoRegQFTMeasState a b foot c tgt'`,
  and its control Born marginal is the EXISTING `prob_partial_meas_twoRegQFTMeasState` fibre sum — no new
  regroup/orthogonality proof needed (maximal reuse).

  This is the "full-footprint marginal in the same fibreCtrl form the compact consumer produces" deliverable.
  The remaining numeric equivalence to the width-`bits` compact target (reindexing the `foot`-fibres back to
  `bits`-fibres via the injectivity `mulInputOf_inj_of_lt`) is a SEPARATE follow-up (see report).

  Reuse only: `twoRegOracleState`/`twoRegQFTMeasState`/`fiberCtrl`/`prob_partial_meas_twoRegQFTMeasState`
  (QFT), `twoRegFullMulInputState` (Shor), `f_to_vec` def, `funbool_to_nat(_lt)`.  No sorry/axioms/native.
-/
import FormalRV.Shor.TwoRegFullMulInputState
import FormalRV.QFT.TwoRegisterQFT.CircuitMeasurement
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.TwoRegFullMulInputMarginal

open FormalRV.Framework (uc_eval basis_vector kron_vec_combine funbool_to_nat funbool_to_nat_lt)
open FormalRV.SQIRPort (prob_partial_meas)
open FormalRV.BQAlgo (cuccaroAdder)
open FormalRV.Shor.WindowedCircuit (mulInputOf)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.QFT.TwoRegisterQFT
  (twoRegOracleState twoRegQFTMeasState liftedTwoRegQFT fiberCtrl prob_partial_meas_twoRegQFTMeasState)
open FormalRV.Shor.TwoRegFullMulInputState (twoRegFullMulInputState)

/-- The basis-vector index that `f_to_vec foot (mulInputOf … v)` occupies. -/
noncomputable def footTargetIdx (w bits numWin v : Nat) : Nat :=
  funbool_to_nat (modNMulFoot w bits numWin) (mulInputOf cuccaroAdder w bits numWin v)

theorem footTargetIdx_lt (w bits numWin v : Nat) :
    footTargetIdx w bits numWin v < 2 ^ modNMulFoot w bits numWin :=
  funbool_to_nat_lt _ _

/-- **The honest full-footprint state IS a compact `twoRegOracleState` at width `foot`** with encoded
    target `footTargetIdx ∘ tgt` — because `f_to_vec = basis_vector ∘ funbool_to_nat` definitionally. -/
theorem twoRegFullMulInputState_eq_oracleState
    (w bits N numWin a b : Nat) (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) :
    twoRegFullMulInputState w bits N numWin a b c tgt
      = twoRegOracleState a b (modNMulFoot w bits numWin) c
          (fun x y => footTargetIdx w bits numWin (tgt x y)) := by
  rfl

/-- **Task 4C step B (full-footprint marginal in fibreCtrl form).**  The control Born probability of the
    QFT-measured full-footprint state equals the target-fibre sum — the SAME `fiberCtrl` formula the compact
    consumer `prob_partial_meas_twoRegQFTMeasState` produces, at data width `foot` with the encoded target. -/
theorem prob_partial_meas_twoRegFullMulInput
    (w bits N numWin a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (c : ℕ → ℕ → ℂ) (tgt : ℕ → ℕ → ℕ) (j k : ℕ) (hj : j < 2 ^ a) (hk : k < 2 ^ b) :
    prob_partial_meas
        (basis_vector (2 ^ (a + b))
          (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))).val)
        (uc_eval (liftedTwoRegQFT a b (modNMulFoot w bits numWin))
          * twoRegFullMulInputState w bits N numWin a b c tgt)
      = ∑ i : Fin (2 ^ modNMulFoot w bits numWin),
          Complex.normSq
            (fiberCtrl a b (modNMulFoot w bits numWin) c
              (fun x y => footTargetIdx w bits numWin (tgt x y)) i
              (kron_vec_combine (⟨j, hj⟩ : Fin (2 ^ a)) (⟨k, hk⟩ : Fin (2 ^ b))) 0) := by
  rw [twoRegFullMulInputState_eq_oracleState w bits N numWin a b c tgt,
      show uc_eval (liftedTwoRegQFT a b (modNMulFoot w bits numWin))
            * twoRegOracleState a b (modNMulFoot w bits numWin) c
                (fun x y => footTargetIdx w bits numWin (tgt x y))
          = twoRegQFTMeasState a b (modNMulFoot w bits numWin) c
                (fun x y => footTargetIdx w bits numWin (tgt x y)) from rfl]
  exact prob_partial_meas_twoRegQFTMeasState a b (modNMulFoot w bits numWin) ha hb c
    (fun x y => footTargetIdx w bits numWin (tgt x y)) j k hj hk

#verify_clean FormalRV.Shor.TwoRegFullMulInputMarginal.twoRegFullMulInputState_eq_oracleState
#verify_clean FormalRV.Shor.TwoRegFullMulInputMarginal.prob_partial_meas_twoRegFullMulInput

end FormalRV.Shor.TwoRegFullMulInputMarginal
