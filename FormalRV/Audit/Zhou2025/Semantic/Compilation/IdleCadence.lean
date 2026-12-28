import FormalRV.Descent.Passes.Noise.IdleCadence

/-!
# Zhou2025 F30: storage rounds every 8 ms, charged at their own error

The paper runs a stored block's syndrome round every 8 ms: "we therefore assume a 10s coherence time
and a QEC round for storage qubits every 8 ms" (`Library/2505.15907/src/main.tex:690`), the
frequency at which "the idle error becomes comparable to the magnitude of gate errors" (`:688`).
It states no storage error.  The two readings of "comparable to gate errors" are:

* a storage round errs as one transversal CNOT step: the paper's Eq. (4) prices a CNOT step at
  `1.73·10⁻¹⁴` at `d = 27` (see `StochasticSuccess`'s note);
* the idle physical error matches the physical gate error, doubling the effective noise of a
  round: `0.1 · (2/10)^14 ≈ 1.6·10⁻¹¹` by the paper's own law.

Both are at least `1.73·10⁻¹⁴`, so this module assumes only `ε_idle ≥ 1.73·10⁻¹⁴`: the paper's
premise, never ours.  The stored row charges every block round at the memory rate `10⁻¹⁵`
(`GidneyEkera2021.Compilation.geRateBlock`, the rate `StochasticSuccess` charges) at the active
1,201,000 ns cadence of the listing of record; it is written out here so that this module needs no
compilation stack.

* `zh_idle_ratio`: at `P = 8,000,000 ns` and `R = 1,201,000 ns`, a storage round's budget is at
  least `P/R` active rounds' budget, at every `ε_idle ≥ 1.73·10⁻¹⁴`;
* `zh_idle_not_cheaper`: so for every split the VM's idle cadence reports (its coverage
  `V_active + V_idle · P/R ≥ V`), the split budget is at least the all-active one.

**Consequence.**  Charged at its own premise, the paper's 8-ms storage cadence cannot raise the
success bound of `StochasticSuccess.success_at_point` (`≥ 0.0010` per run, from the all-active
count): what the cadence saves is syndrome rounds, which no runtime or success figure here prices.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Zhou2025.Compilation

open FormalRV.Descent.Passes

/-- The memory rate of one block round at `d = 27`, `C · Λ^{−(d+1)/2}` with `C = 0.1`, `Λ = 10`. -/
noncomputable abbrev zhRateRound : ℝ := 1 / 10 ^ 15

/-- The coverage factor `P/R`: the 8-ms storage period over the 1,201,000 ns round. -/
noncomputable def zhIdleFactor : ℝ := 8000000 / 1201000

/-- **A storage round costs at least `P/R` active rounds** at every `ε_idle ≥ 1.73·10⁻¹⁴`. -/
theorem zh_idle_ratio (εi : ℝ) (hεi : 173 / 10 ^ 16 ≤ εi) (hεi1 : εi < 1) :
    zhIdleFactor * (zhRateRound / (1 - zhRateRound)) ≤ εi / (1 - εi) := by
  have h0 : zhIdleFactor * (zhRateRound / (1 - zhRateRound)) ≤ (173 / 10 ^ 16) /
    (1 - 173 / 10 ^ 16) := by
    norm_num [zhIdleFactor, zhRateRound]
  exact h0.trans (rate_budget_mono hεi hεi1)

/-- **The idle cadence lowers no budget at the paper's premise**: every split with the VM's coverage
charges at least the all-active rounds' budget. -/
theorem zh_idle_not_cheaper (V Va Vi : ℕ) (εi : ℝ)
    (hcov : (V : ℝ) ≤ Va + zhIdleFactor * Vi) (hεi : 173 / 10 ^ 16 ≤ εi) (hεi1 : εi < 1) :
    (V : ℝ) * (zhRateRound / (1 - zhRateRound)) ≤
      ((capsOf (idleSplit Va Vi zhRateRound εi)).map (fun q ↦ q / (1 - q))).sum :=
  idleSplit_ge V Va Vi zhIdleFactor zhRateRound εi hcov (by norm_num [zhRateRound])
    (zh_idle_ratio εi hεi hεi1)

#verify_clean zh_idle_ratio
#verify_clean zh_idle_not_cheaper

end FormalRV.Audit.Zhou2025.Compilation
