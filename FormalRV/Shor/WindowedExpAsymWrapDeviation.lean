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
import FormalRV.Shor.GidneyInPlace.Primitives.Def.ApproxOp
import FormalRV.Shor.GidneyInPlace.OutOfPlaceCoset.Proof.CosetFold
import FormalRV.Arithmetic.Windowed.WindowedCosetDeviation
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.WindowedCircuit

open scoped BigOperators
open FormalRV.SQIRPort (QState)
open FormalRV.Shor.CosetBornWeight (bornWeightOn uniformAmp uniformBornWeight_eq_count)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Shor.GidneyInPlace.CosetFold (cosetState_bornWeightOn_eq)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow)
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

/-- **The concrete bad accumulator set for the selected-coset gate.**  The top-wrap representatives of the
    coset window of residue `1`: representatives `1 + j·N` whose window index `j = (v−1)/N` lies in the wrap
    window `[2^cm − numAdds·adv, 2^cm)`.  A `filter` of the real `cosetWindow` — the coset accumulator's own
    bad set, not a generic uniform set. -/
def selectedCosetBad (bits N cm numAdds adv : Nat) : Finset (Fin (2 ^ bits)) :=
  (cosetWindow (2 ^ bits) N cm 1).filter (fun v => 2 ^ cm - wrapWindow numAdds adv ≤ ((v : Nat) - 1) / N)

/-- The selected-coset bad set is inside the coset window. -/
theorem selectedCosetBad_subset (bits N cm numAdds adv : Nat) :
    selectedCosetBad bits N cm numAdds adv ⊆ cosetWindow (2 ^ bits) N cm 1 :=
  Finset.filter_subset _ _

/-- **Cardinality of the bad set ≤ `numAdds·adv`** — the wrap window holds at most `numAdds·adv` indices.
    Injects `v ↦ (v−1)/N` into `Ico (2^cm − numAdds·adv) (2^cm)`. -/
theorem selectedCosetBad_card_le (bits N cm numAdds adv : Nat) (hN : 0 < N) :
    (selectedCosetBad bits N cm numAdds adv).card ≤ numAdds * adv := by
  have hidx : ∀ v ∈ selectedCosetBad bits N cm numAdds adv,
      ((v : Nat) - 1) / N < 2 ^ cm ∧ 2 ^ cm - wrapWindow numAdds adv ≤ ((v : Nat) - 1) / N
      ∧ (v : Nat) = 1 + (((v : Nat) - 1) / N) * N := by
    intro v hv
    have hfil : 2 ^ cm - wrapWindow numAdds adv ≤ ((v : Nat) - 1) / N := by
      rw [selectedCosetBad, Finset.mem_filter] at hv; exact hv.2
    have hw := selectedCosetBad_subset bits N cm numAdds adv hv
    rw [mem_cosetWindow (2 ^ bits) N cm 1 hN] at hw
    obtain ⟨j, hj, hvj⟩ := hw
    have h1 : (v : Nat) - 1 = j * N := by rw [hvj]; omega
    have hjv : ((v : Nat) - 1) / N = j := by rw [h1]; exact Nat.mul_div_cancel j hN
    refine ⟨?_, hfil, ?_⟩
    · rw [hjv]; exact hj
    · rw [hjv, hvj]
  have hcard : (selectedCosetBad bits N cm numAdds adv).card
      ≤ (Finset.Ico (2 ^ cm - wrapWindow numAdds adv) (2 ^ cm)).card := by
    refine Finset.card_le_card_of_injOn (fun v => ((v : Nat) - 1) / N) (fun v hv => ?_) (fun v hv w hw hvw => ?_)
    · obtain ⟨hlt, hge, _⟩ := hidx v hv
      exact Finset.mem_Ico.mpr ⟨hge, hlt⟩
    · obtain ⟨_, _, hveq⟩ := hidx v (Finset.mem_coe.mp hv)
      obtain ⟨_, _, hweq⟩ := hidx w (Finset.mem_coe.mp hw)
      have hvw' : ((v : Nat) - 1) / N = ((w : Nat) - 1) / N := hvw
      apply Fin.ext; rw [hveq, hweq, hvw']
  calc (selectedCosetBad bits N cm numAdds adv).card
      ≤ (Finset.Ico (2 ^ cm - wrapWindow numAdds adv) (2 ^ cm)).card := hcard
    _ = 2 ^ cm - (2 ^ cm - wrapWindow numAdds adv) := Nat.card_Ico _ _
    _ ≤ wrapWindow numAdds adv := by omega
    _ = numAdds * adv := rfl

/-- **★ Deliverable C — the concrete bad-set Born bound on the ACTUAL Zalka coset state.**  The Born weight
    the real `cosetState (2^bits) N cm 1` places on the selected-coset bad set is `≤ numAdds·adv / 2^cm`.
    Reuses `cosetState_bornWeightOn_eq` (`= |B ∩ window| / 2^cm`) with `B ⊆ window` and
    `selectedCosetBad_card_le`.  This is the gate-specific `coset_wrap_le`/`ideal_wrap_le` witness value. -/
theorem selectedCoset_accumulator_bornWeight_le (bits N cm numAdds adv : Nat) (hN : 0 < N) :
    bornWeightOn (cosetState (2 ^ bits) N cm 1) (selectedCosetBad bits N cm numAdds adv)
      ≤ (numAdds * adv : ℝ) / (2 ^ cm : ℝ) := by
  rw [cosetState_bornWeightOn_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ cm := by positivity
  gcongr
  exact_mod_cast le_trans (Finset.card_filter_le _ _)
    (selectedCosetBad_card_le bits N cm numAdds adv hN)

#verify_clean FormalRV.Shor.WindowedCircuit.selectedCoset_wrap_bornWeight_le_count
#verify_clean FormalRV.Shor.WindowedCircuit.selectedCoset_accumulator_wrap_bornWeight_le
#verify_clean FormalRV.Shor.WindowedCircuit.selectedCosetBad_card_le
#verify_clean FormalRV.Shor.WindowedCircuit.selectedCoset_accumulator_bornWeight_le

end FormalRV.Shor.WindowedCircuit
