import FormalRV.Descent.Passes.Noise.StochasticValue

/-!
# Storage rounds at their own error: the idle cadence's two counts in a stochastic budget

The resource VM's idle cadence (`idle_period` `P` on `spec maintenance`; rule 3 of
`docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md`) reports, over the maintained blocks, the rounds
run at the active cadence `V_active` (one every `round` `R`) and the storage rounds `V_idle` (one
every `P`), both upper bounds, with coverage `V_active + V_idle · P / R ≥ V`, where `V` is the
rounds at the active cadence throughout (`block_rounds`).  The success model then charges

    V_active · ε_round + V_idle · ε_idle,

`ε_idle` the error of one storage round after `P` of idling: a premise of its own, never `ε_round`.

* `idleSplit`: the two classes of block rounds;
* `idleSplit_budget`: their budget `V_active · b(ε_round) + V_idle · b(ε_idle)`, `b(q) = q/(1 − q)`;
* `idleSplit_ge`: when a storage round's budget is at least `P/R` active rounds' budget, the split
  charges at least the all-active budget `V · b(ε_round)`: the cadence cannot raise a success bound;
* `rate_budget_mono`: `b` is monotone below 1.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

/-- The block rounds under an idle cadence: `Va` active rounds at `εr`, `Vi` storage rounds at
`εi`. -/
def idleSplit (Va Vi : ℕ) (εr εi : ℝ) : List (ℕ × ℝ) := [(Va, εr), (Vi, εi)]

/-- The split's budget is `Va · b(εr) + Vi · b(εi)`. -/
theorem idleSplit_budget (Va Vi : ℕ) (εr εi : ℝ) :
    ((capsOf (idleSplit Va Vi εr εi)).map (fun q ↦ q / (1 - q))).sum
      = (Va : ℝ) * (εr / (1 - εr)) + (Vi : ℝ) * (εi / (1 - εi)) := by
  rw [capsOf_budget]
  simp [idleSplit]

/-- **The cadence cannot lower the budget** when a storage round's budget is at least `k` active
rounds', `k` the coverage factor `P/R`: from `V ≤ Va + k · Vi`, the split charges at least
`V · b(εr)`. -/
theorem idleSplit_ge (V Va Vi : ℕ) (k εr εi : ℝ) (hcov : (V : ℝ) ≤ Va + k * Vi)
    (hr : 0 ≤ εr / (1 - εr)) (hi : k * (εr / (1 - εr)) ≤ εi / (1 - εi)) :
    (V : ℝ) * (εr / (1 - εr)) ≤
    ((capsOf (idleSplit Va Vi εr εi)).map (fun q ↦ q / (1 - q))).sum := by
  rw [idleSplit_budget]
  have hVi : (0 : ℝ) ≤ Vi := Nat.cast_nonneg _
  calc (V : ℝ) * (εr / (1 - εr)) ≤ (Va + k * Vi) * (εr / (1 - εr)) :=
        mul_le_mul_of_nonneg_right hcov hr
    _ = Va * (εr / (1 - εr)) + Vi * (k * (εr / (1 - εr))) := by ring
    _ ≤ Va * (εr / (1 - εr)) + Vi * (εi / (1 - εi)) := by gcongr

/-- `q ↦ q/(1 − q)` is monotone below 1. -/
theorem rate_budget_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ≤ b / (1 - b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

#verify_clean idleSplit_budget
#verify_clean idleSplit_ge
#verify_clean rate_budget_mono

end FormalRV.Descent.Passes
