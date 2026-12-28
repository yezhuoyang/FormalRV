import FormalRV.Shor.OrderFinding.RepeatedRuns
import FormalRV.Shor.EkeraHastad.MultiRun
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Beverland2022.Semantic.Composition.SourceSuccess

/-!
# Beverland 2022: re-running a failed attempt

The paper prices one run and says a failed run is detected, since factors can be checked, and
re-run. Three statements make that a number of runs.

* A run's result is judged by the factor test: `MultiRun.factorTest_sound` accepts only real
  factors, so stopping at the first accepted run never stops at a wrong answer
  (`accepted_is_a_factorisation`).
* `expected_runs_of_success`: with every run succeeding with probability at least `s·f`, given the
  failures before it, the expected number of runs up to the first accepted one is at most `1/(s·f)`.
* `floor_at_paper`: `f` at the paper's own point. `Beverland2022.success` states the model: the idle
  and magic-state terms by union, times the synthesis share `8/9`, `f ≥ 0.798`.

`s`, the noiseless source success, is a hypothesis here (`Semantic/Composition/SourceSuccess`). That
the paper's model describes our compiled run is not proved here: the layers' composition needs a
fault-tolerant lowering of the table write (B22 F20), and the System row replaces the attempt's
time.

`expected_runs_at_assumed` composes the two bounds: with every run, whatever failed before it,
succeeding with probability at least the source bound of `SourceSuccess.bound_at_assumed` times the
paper's floor, the first accepted run comes after at most `1.259` runs on average. The paper prices
one run. The premise `hfail` is that composition. Its source factor is proved for the parsed program
at the assumed point (`Semantic/Composition/Point.bv_source_success_at_assumed`): from the parsed
`requires` at `cm = 44`, `nA = 2048`, `ehL = 1024`, a noiseless run reads a recoverable outcome with
probability at least `0.9958`. So `hfail` rests only on (i) what RSA-2048's instance supplies, its
factorisation `N = p·q`, the logarithm `d` and the period guard, (ii) independent runs, and (iii)
that the paper's fault model describes the compiled run, which needs the fault-tolerant table write
(B22 F20, our lowering).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.RerunOnFailure

open FormalRV.Shor.EkeraHastad.MultiRun (factorTest factorTest_sound)
open FormalRV.Shor.RepeatedRuns (expected_shots_le)

/-- An accepted result is a factorisation. -/
theorem accepted_is_a_factorisation {m N d a b : ℕ} (h : factorTest m N d = some (a, b)) :
    a * b = N ∧ 1 < a ∧ 1 < b :=
  factorTest_sound h

/-- The logical failures of a run at the paper's point, by union (`Beverland2022.success`): the
idle tile-steps at `3·10⁻¹⁶` and the `1.49·10¹⁰` T states at `5.51·10⁻¹³`. -/
def unionBudget : ℚ := 313416300000000 * (3 / 10 ^ 16) + 14900000000 * (551 / 10 ^ 15)

/-- The share of a run left after logical failures and synthesis, at the paper's point. -/
def runFloor : ℚ := 8 / 9 * (1 - unionBudget)

theorem floor_at_paper : (798 / 1000 : ℚ) ≤ runFloor ∧ runFloor ≤ 1 := by
  constructor <;> norm_num [runFloor, unionBudget]

/-- **The expected number of runs.** A run succeeds with probability at least `s·f`, whatever failed
before it (`fail i ≤ 1 − s·f`): the first accepted run comes after at most `1/(s·f)` runs on
average. -/
theorem expected_runs_of_success {s f : ℝ} (hs : 0 < s) (hf : 0 < f) (hsf : s * f ≤ 1)
    (fail : ℕ → ℝ) (h0 : ∀ i, 0 ≤ fail i) (hfail : ∀ i, fail i ≤ 1 - s * f) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤ 1 / (s * f) :=
  expected_shots_le (mul_pos hs hf) hsf fail h0 hfail

/-- At the paper's own floor: `1/(s·0.798)` runs. -/
theorem expected_runs_at_paper {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (fail : ℕ → ℝ) (h0 : ∀ i, 0 ≤ fail i) (hfail : ∀ i, fail i ≤ 1 - s * (798 / 1000)) :
    ∑' k, ∏ i ∈ Finset.range k, fail i ≤ 1 / (s * (798 / 1000)) :=
  (expected_runs_of_success hs (by norm_num) (by nlinarith) fail h0 hfail).2

/-- **The expected number of runs at the assumed point**: a run that succeeds with probability at
least the source bound at the assumed point (`≥ 0.9958`) times the paper's floor `0.798`, whatever
failed before it, is accepted after at most `1.259` runs on average. -/
theorem expected_runs_at_assumed (fail : ℕ → ℝ) (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤ 1 - GERunway.rwComplBound
      (FormalRV.Shor.EkeraHastad.Recover.ehTail 1024 1024 (2 ^ 1031) (2 ^ 1017))
      (2 * 615 * (1 * 419 + 1 + 1)) 44 * (798 / 1000)) :
    ∑' k, ∏ i ∈ Finset.range k, fail i ≤ 1259 / 1000 := by
  have hs := FormalRV.Audit.Beverland2022.Semantic.bound_at_assumed
  have h := expected_runs_at_paper (s := 9958 / 10000) (by norm_num) (by norm_num) fail h0
    (fun i ↦ (hfail i).trans (by linarith))
  exact h.trans (by norm_num)

#verify_clean accepted_is_a_factorisation
#verify_clean floor_at_paper
#verify_clean expected_runs_of_success
#verify_clean expected_runs_at_paper
#verify_clean expected_runs_at_assumed
#print axioms expected_runs_at_assumed

end FormalRV.Audit.Beverland2022.RerunOnFailure
