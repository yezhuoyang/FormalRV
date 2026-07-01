/-
  FormalRV.Shor.WindowedCircuit — WindowedExpAsymWrapDeviation: deliverable D (concrete start of
  `selectedCoset_accumulator_wrap_offBad`).  The bad-offset set for the coset accumulator is the top wrap
  window of the pad register (`WindowedCosetDeviation.badOffsets`).  We prove, reusing ONLY the existing
  `CosetBornWeight` and `WindowedCosetDeviation` machinery, that the Born weight of a UNIFORM accumulator state
  on any bad set whose cardinality is `≤ badOffsets.card` is bounded by `numAdds·adv / 2^gpad` — the exact
  wrap-probability bound `wrapProbCount_le` provides.  This is the deviation component that replaces the
  off-wrap EXACT hypotheses; it feeds `prob_partial_meas_basis_dataPerm_offBad` → `CosetMarginalRelabel` →
  `coset_shor_succeeds_marginal`.  No sorry / new axioms / native_decide.
-/
import FormalRV.Shor.CosetBornWeight
import FormalRV.Arithmetic.Windowed.WindowedCosetDeviation
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open scoped BigOperators
open FormalRV.SQIRPort (QState)
open FormalRV.Shor.CosetBornWeight (bornWeightOn uniformAmp uniformBornWeight_eq_count)
open FormalRV.Arithmetic.Windowed.WindowedCosetDeviation (badOffsets badOffsets_card_le wrapWindow)

/-- **Born weight of a uniform state on a small set ≤ the wrap-count fraction.**  If a state is the uniform
    amplitude `uniformAmp gpad` on a set `B` with `B.card ≤ numAdds·adv`, then its Born weight on `B` is
    `≤ numAdds·adv / 2^gpad`.  Reuses `uniformBornWeight_eq_count`. -/
theorem selectedCoset_wrap_bornWeight_le_count {gpad : Nat} (s : QState (2 ^ gpad))
    (B : Finset (Fin (2 ^ gpad))) (numAdds adv : Nat) (hcard : B.card ≤ numAdds * adv)
    (hamp : ∀ i ∈ B, s i 0 = uniformAmp gpad) :
    bornWeightOn s B ≤ (numAdds * adv : ℝ) / (2 ^ gpad : ℝ) := by
  rw [uniformBornWeight_eq_count s B gpad hamp]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ gpad := by positivity
  gcongr
  exact_mod_cast hcard

/-- **★ Deliverable D (concrete component of `selectedCoset_accumulator_wrap_offBad`).**  The bad-offset set is
    the top wrap window `badOffsets gpad numAdds adv`.  For a UNIFORM coset accumulator state, the Born weight
    on any bad set no larger than `badOffsets` is bounded by the wrap-count fraction `numAdds·adv / 2^gpad`.
    Combines `selectedCoset_wrap_bornWeight_le_count` with the existing `badOffsets_card_le`
    (`badOffsets.card ≤ numAdds·adv`).  This is the `coset_wrap_le` / `ideal_wrap_le` field a
    `CosetMarginalRelabel` needs for THIS gate. -/
theorem selectedCoset_accumulator_wrap_bornWeight_le {gpad : Nat} (s : QState (2 ^ gpad))
    (B : Finset (Fin (2 ^ gpad))) (numAdds adv : Nat)
    (hcard : B.card ≤ (badOffsets gpad numAdds adv).card)
    (hamp : ∀ i ∈ B, s i 0 = uniformAmp gpad) :
    bornWeightOn s B ≤ (numAdds * adv : ℝ) / (2 ^ gpad : ℝ) := by
  refine selectedCoset_wrap_bornWeight_le_count s B numAdds adv ?_ hamp
  have h := badOffsets_card_le gpad numAdds adv
  unfold wrapWindow at h
  exact le_trans hcard h

#verify_clean FormalRV.Shor.WindowedCircuit.selectedCoset_wrap_bornWeight_le_count
#verify_clean FormalRV.Shor.WindowedCircuit.selectedCoset_accumulator_wrap_bornWeight_le

end FormalRV.Shor.WindowedCircuit
