import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutInstrument

/-!
# The authored parity sum is the readout instrument's phase

This module shows that the authored parity sum equals the maintained readout instrument's phase:
`phase_as_sum` writes `phase` as a signed parity sum over the data band, and `phase_word` evaluates it when
the data band holds a word `y`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025

namespace ReadoutGraphPhase

open scoped BigOperators
open FormalRV.Audit.Gidney2025.HoareXReadoutInstrument

theorem phase_as_sum (base stride W m : Nat) (f : Nat → Bool) :
    phase base stride W m f = (-1 : ℂ) ^
      (∑ k ∈ Finset.range W, (if m.testBit k then 1 else 0 : Nat) *
        (if f (base + stride * k) then 1 else 0 : Nat)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro k _
  cases hm : m.testBit k <;> cases hf : f (base + stride * k) <;> simp [hm, hf]

theorem phase_word (base stride W m y : Nat) (f : Nat → Bool)
    (hf : ∀ k < W, f (base + stride * k) = y.testBit k) :
    phase base stride W m f = (-1 : ℂ) ^
      (∑ k ∈ Finset.range W, (if m.testBit k then 1 else 0 : Nat) *
        (if y.testBit k then 1 else 0 : Nat)) := by
  rw [phase_as_sum]
  congr 1
  exact Finset.sum_congr rfl (fun k hk ↦ by rw [hf k (Finset.mem_range.mp hk)])

#verify_clean phase_as_sum
#verify_clean phase_word

end ReadoutGraphPhase

end FormalRV.Audit.Gidney2025
