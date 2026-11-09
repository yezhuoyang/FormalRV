import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointEndToEnd
import FormalRV.Audit.Gidney2025.Semantic.Compilation.RecoverSuccess
import FormalRV.Audit.Gidney2025.Semantic.Composition.Success.SharpMass
import FormalRV.Shor.EkeraHastad.MultiRunUnique
import FormalRV.Shor.OrderFinding.RepeatedRunsSuccesses
import FormalRV.QParamSpec.Basis.Probability.PureEventComplement

/-!
# Gidney 2025 at the paper point: the multi-run event

The parsed row judges a run by one useful pair, proved at `≥ 13/100`, and that is what sets the row's
`9 × 1/(1/8) = 72` expected runs against the paper's 9.2. The paper's recovery (Ekerå, DCC 2020) does not
ask of a sample that it be a good pair, only that its argument be small enough for the lattice step.
This module proves the figures for that event, at the point `Resource/Inputs/Instance/rsa2048.inputs`
(`s = 8`: `m = mx − my = 1024`, `ℓ = my = 128`), with a sample useful when its argument is below
`A = 2^1034`, `2^10` times the `2^m` of the good-pair bound.

* `paper_point_useful_mass`: under the paper's Assumption 2 for this event, a run is useful with
  probability at least `0.9252`. Against the paper's `1 − S − ε/S` at the program's mask, `0.9429`.
* `paper_point_expected_runs`: `s + 1 = 9` useful runs take at most `9.73` expected runs.
* `recoverAny_at_point`: from a list of runs holding `s + 1` useful ones, the classical recovery returns a
  factorisation (`MultiRun.recoverAny_factors`, no lattice premise).
* `ideal_unique_at_point`: on the ideal distribution, `9` useful samples leave a second candidate with
  probability at most `2^{-10}` (`MultiRun.wrong_candidate_mass_le`), so `9` samples are enough.
* `paper_point_success_fault`: every realisation of the compiled artifact under independent
  stochastic faults of budget `Λ` gives a useful sample with probability at least
  `exp(−Λ)·(0.9252 − 2·10⁻⁹·32)` (`Compilation.rec_success_fault_of_mass`); a useful sample is
  compatible with the true logarithm (`MultiRun.compatible_of_recoverable`), which is what
  `recoverAny_at_point` counts.
* `g25_value_useful`, `paper_point_expected_runs_fault`: at the published rates over the System
  row's time (`Λ = 1.0451`, `Compilation.g25_budget`) a run is useful with probability at least
  `0.3253`, and `9` useful runs take at most `27.67` expected runs. This is the shot count of the
  `gidney2025` rows (`compiler/analysis/system_sensitivity/shot_count.ml`); it replaced one useful
  pair at `1/8` on 2 November 2026.

The named premises are the paper's Assumption 2 for this event, independence of the runs, and, for the
classical cost alone, `MultiRun.EkeraEnumeration`, which this module does not use.

**Authors' gaps.**
* The classical cost: Ekerå (DCC 2020) bounds the lattice enumeration's cost by heuristic estimates and
  simulations, not by a theorem; `MultiRun.EkeraEnumeration` states it as the paper's premise. The
  quantum figures here do not use it.
* The linear count `1 − S − ε/S`: `linear_count_not_implied_at_point`. The deviation theorems give the
  reference's failure and the squared distance `2δ/W` of the masked state from it. A reference failing
  with probability `0.0482` (below the mask's share `0.0565`) and a state at squared distance
  `0.00075 ≤ 2δ/W` can fail with probability `0.0606`, more than the reference's failure plus `δ/W`, the
  linear count's form. So the paper's formula needs a fact it does not state: that the approximation
  error adds failure probability without interfering with the failure amplitude. `0.9252` is what the
  distance gives, cross term included, at the program's mask.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 5000

namespace FormalRV.Audit.Gidney2025.PaperPointMultiRun

open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.Audit.Gidney2025.PaperPointEndToEnd
open FormalRV.Audit.Gidney2025.PaperPointTables (TR pctx tables_at tbarR params pa_Tbar)
open Classical
open FormalRV.Shor.EkeraHastad.Recover (ehTail)
open FormalRV.Shor.EkeraHastad.MultiRun (Compatible recoverAny recoverAny_factors keepBound)
open FormalRV.Shor.RepeatedRuns (negBin negBin_mean_le)

/-- The cutoff of a useful sample: `2^10` times the good-pair bound's `2^m`. -/
abbrev usefulA : Nat := 2 ^ 1034

/-- The recovery's failure bound at `ℓ = 128`, `m = 1024`, `A = 2^1034`, `r₀ = 1`. The separation `r₀`
is unused by the multi-run event, so it is the smallest. -/
theorem ehTail_point : ehTail 128 1024 usefulA 1 ≤ 401 / 1000000 := by
  simp only [ehTail]
  norm_num

theorem mx_my : uP "my" = 128 ∧ uP "mx" - uP "my" = 1024 := by
  constructor <;> rfl

/-- **The margin of `0.9252` at the point.** -/
theorem paper_point_sharp_margin : SharpMargin usefulA 1 uP (9252 / 10000) := by
  obtain ⟨h1, h2⟩ := mx_my
  have hη : readoutEta uP ≤ 3 / 10 ^ 6 := by
    unfold readoutEta
    rw [show uP "mx" = 1152 from rfl, show uP "my" = 128 from rfl,
      show uP "gradBits" = 32 from rfl, div_le_iff₀ (by positivity)]
    have hpi := Real.pi_le_four
    push_cast
    nlinarith
  have hη' : readoutEta uP ≤ 3 / 1000000 := hη.trans (by norm_num)
  have hd : Real.sqrt (2 * (accDelta uP : ℝ) / (2 : ℝ) ^ uP "maskBits") ≤ 349 / 10000 := by
    rw [accDelta_uP, show uP "maskBits" = 28 from rfl, Real.sqrt_le_iff]
    norm_num
  have ht := ehTail_point
  unfold SharpMargin
  rw [h2, h1]
  have hL : (97116 / 100000 : ℝ) ≤ Real.sqrt ((1 - maskShare uP) * (1 - ehTail 128 1024 usefulA 1)) := by
    rw [Real.le_sqrt' (by norm_num)]
    unfold maskShare
    rw [tModN_uP, show uP "maskBits" = 28 from rfl]
    have hS : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ 28 / ((4753864465 : ℕ) : ℝ) := by norm_num
    calc (97116 / 100000 : ℝ) ^ 2
        ≤ (1 - (2 : ℝ) ^ 28 / ((4753864465 : ℕ) : ℝ)) * (1 - 401 / 1000000) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hS
  constructor
  · exact hη'.trans ((by norm_num : (3 / 1000000 : ℝ) ≤ 97116 / 100000).trans hL)
  · set r := Real.sqrt ((1 - maskShare uP) * (1 - ehTail 128 1024 usefulA 1)) with hr
    have hroot : (97115 / 100000 : ℝ) ≤ r - readoutEta uP := by
      have : (97116 / 100000 : ℝ) - 3 / 1000000 ≤ r - readoutEta uP := sub_le_sub hL hη'
      exact (by norm_num : (97115 / 100000 : ℝ) ≤ 97116 / 100000 - 3 / 1000000).trans this
    have hsq : (97115 / 100000 : ℝ) ^ 2 ≤ (r - readoutEta uP) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hroot 2
    have hf : Real.sqrt (1 - (r - readoutEta uP) ^ 2) ≤ 23847 / 100000 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have h9 : (1 : ℝ) - (97115 / 100000) ^ 2 ≤ (23847 / 100000) ^ 2 := by norm_num
      exact (sub_le_sub_left hsq 1).trans h9
    have hs0 := Real.sqrt_nonneg (1 - (r - readoutEta uP) ^ 2)
    have hd0 := Real.sqrt_nonneg (2 * (accDelta uP : ℝ) / (2 : ℝ) ^ uP "maskBits")
    have hsum : Real.sqrt (1 - (r - readoutEta uP) ^ 2) +
        Real.sqrt (2 * (accDelta uP : ℝ) / (2 : ℝ) ^ uP "maskBits") ≤ 23847 / 100000 + 349 / 10000 := add_le_add hf hd
    have := pow_le_pow_left₀ (add_nonneg hs0 hd0) hsum 2
    exact this.trans (by norm_num)

/-- **A run at the paper point is useful with probability at least `0.9252`**, under the paper's
Assumption 2 for the event. -/
theorem paper_point_useful_mass (hA2 : Assumption2On (recEv usefulA 1 uP) uP) :
    (9252 / 10000 : ℝ) ≤ progMassOn (wordEv (recEv usefulA 1 uP) uP) TR uP :=
  progMassOn_recEv_sharp (topFuel 0 uP) pctx TR uP hu_P hrb_P tables_at
    (paper_point_requires_at_top_fuel 0) usefulA 1 (by decide) (by positivity) (by norm_num)
    (by rw [mx_my.2]; exact Nat.one_le_two_pow)
    (by rw [mx_my.2, mx_my.1]; exact ehTail_point.trans (by norm_num))
    (residue_fuel_le (0 + 1) uP) hA2 (9252 / 10000) paper_point_sharp_margin

/-- **`s + 1 = 9` useful runs take at most `9.73` expected runs**, for independent runs of success
`p ≥ 0.9252`. The row's `72` uses `1/8` for one useful pair; the paper states 9.2. -/
theorem paper_point_expected_runs {p : ℝ} (hb : (9252 / 10000 : ℝ) ≤ p) (hp1 : p ≤ 1) :
    ∑' j : ℕ, ((j + 8 + 1 : ℕ) : ℝ) * negBin 8 p j ≤ 973 / 100 := by
  have h := negBin_mean_le 8 (b := 9252 / 10000) (by norm_num) hb hp1
  have he : (((8 : ℕ) : ℝ) + 1) / (9252 / 10000) ≤ 973 / 100 := by norm_num
  linarith

/-- **`s + 1` useful runs among any others give the factors.** Whatever else the list holds, as soon
as `9` of its samples are compatible with the true logarithm, the classical recovery returns a
factorisation of `N`. No lattice premise. -/
theorem recoverAny_at_point {N d p q : ℕ} {runs : List (ℕ × ℕ)} (hp : 1 < p) (hpq : p ≤ q)
    (hN : N = p * q) (hS : 2 * (d + 2 ^ 1024 + 1) = p + q) (hd : d < 2 ^ 1024)
    (hk : 9 ≤ (runs.filter fun s ↦ decide (Compatible 128 1024 usefulA d s)).length) :
    ∃ a b, recoverAny 128 1024 usefulA N 9 runs = some (a, b) ∧ a * b = N ∧ 1 < a ∧ 1 < b :=
  recoverAny_factors hp hpq hN hS hd hk

/-- **`9` useful ideal samples leave one candidate, except with probability `2^{-10}`.** The
chance of keeping one wrong candidate is below `2^{-115}`. -/
theorem ideal_unique_at_point : (2 : ℝ) ^ 1024 * keepBound 128 1024 usefulA ^ 9 ≤ 1 / 2 ^ 10 := by
  have hk : keepBound 128 1024 usefulA ≤ 1 / 2 ^ 115 := by
    simp only [keepBound, usefulA]
    norm_num
  have hk0 : 0 ≤ keepBound 128 1024 usefulA := by
    simp only [keepBound, usefulA]
    positivity
  have h9 := pow_le_pow_left₀ hk0 hk 9
  calc (2 : ℝ) ^ 1024 * keepBound 128 1024 usefulA ^ 9
      ≤ (2 : ℝ) ^ 1024 * (1 / 2 ^ 115) ^ 9 := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ ≤ 1 / 2 ^ 10 := by norm_num

/-- **A run of `Gidney2025.qppm` at the paper point, under independent stochastic faults, gives a
useful sample.** Every realisation `N` of the artifact with stochastic faults at rates `qs` below one
and budget `Σ q/(1 − q) ≤ Λ` meets the useful event (argument below `2^1034`) with probability at
least `exp(−Λ)·(0.9252 − 2·10⁻⁹·32)`, from every admitted input, under the paper's Assumption 2 for
the event. -/
theorem paper_point_success_fault (hA2 : Assumption2On (recEv usefulA 1 uP) uP)
    (D Bmax Rmax ab mb ma n : Nat) (hdata : uP "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uP "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenvP
      (admitCallB g25SourceGadgets D aenvP (synthOKB D aenvP) n) (synthOKB D aenvP) params 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP ab mb ma params
      g25Artifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uP "dim") → Square (uP "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP (uP "dim") ab mb ma params
      g25Artifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uP "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uP) pctx (uP "dim") trow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uP "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (9252 / 10000 - 2 / 10 ^ 9 * 32) ≤
      (eventProb gDefs (topFuel 0 uP) pctx (uP "dim") (N ρ) (recPred usefulA 1)).re := by
  have h := rec_success_fault_of_mass 0 pctx TR uP aenvP params tbarR hu_P hrb_P ht_P pa_Tbar
    tables_at hPmA_P hPm1A_P hT_P hv_P (paper_point_requires_at_top_fuel 0) usefulA 1
    (.div (.lit 9252) (.lit 10000)) (9252 / 10000) (by simp only [SExpr.evalF]; norm_num)
    (paper_point_useful_mass hA2) D Bmax Rmax ab mb ma n hdata hD hA' hR hM hadm f F' sites r hfit
    hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl
  rwa [show uP "gradBits" = 32 from rfl] at h

/-- **A useful run at the published rates**: `exp(−1.0451) · s ≥ 0.3253` for a noiseless bound
`s ≥ 0.9252 − 2·10⁻⁹·32`. `Λ = 1.0451` is `Compilation.g25_budget`, the `.qppm`'s locations over the
System row's time. -/
theorem g25_value_useful (s : ℝ) (hs : 925199936 / 1000000000 ≤ s) :
    (3253 : ℝ) / 10 ^ 4 ≤ Real.exp (-(10451 / 10000)) * s :=
  le_exp_neg_mul_of_exp_le (exp_nat_add_le (n := 1) (by norm_num) exp_451_le) (by norm_num)
    (by norm_num) hs

/-- **`s + 1 = 9` useful runs take at most `27.67` expected runs at the published rates**, for
independent runs each useful with probability `p ≥ 0.3253` (`g25_value_useful`). -/
theorem paper_point_expected_runs_fault {p : ℝ} (hb : (3253 / 10000 : ℝ) ≤ p) (hp1 : p ≤ 1) :
    ∑' j : ℕ, ((j + 8 + 1 : ℕ) : ℝ) * negBin 8 p j ≤ 2767 / 100 := by
  have h := negBin_mean_le 8 (b := 3253 / 10000) (by norm_num) hb hp1
  have he : (((8 : ℕ) : ℝ) + 1) / (3253 / 10000) ≤ 2767 / 100 := by norm_num
  linarith

/-- **The paper's linear count does not follow from the deviation bound** at the point (`δ = 162955`,
`W = 2^28`). Two unit vectors: the reference fails with probability `81/1681 ≈ 0.0482`, below the mask's
share `2^28/4753864465 ≈ 0.0565`; the state is at squared distance `2/2665 ≈ 0.00075 ≤ 2δ/W`, and it
fails with probability `256/4225 ≈ 0.0606`, more than the reference's failure plus `δ/W`. -/
theorem linear_count_not_implied_at_point :
    ∃ ψ φ : Matrix (Fin 2) (Fin 1) ℂ,
      (∑ i, Complex.normSq (ψ i 0)) = 1 ∧ (∑ i, Complex.normSq (φ i 0)) = 1 ∧
      (∑ i, Complex.normSq (ψ i 0 - φ i 0)) ≤ 2 * (162955 : ℝ) / (2 : ℝ) ^ 28 ∧
      1 - (∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (φ i 0)) ≤
        (2 : ℝ) ^ 28 / ((4753864465 : ℕ) : ℝ) ∧
      (1 - (∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (φ i 0))) + (162955 : ℝ) / (2 : ℝ) ^ 28 <
        1 - ∑ i ∈ ({0} : Finset (Fin 2)), Complex.normSq (ψ i 0) := by
  obtain ⟨ψ, φ, hψ, hφ, hd, hf, hgap⟩ :=
    FormalRV.QParamSpec.BasisPureEventDistance.no_linear_count (40 / 41) (9 / 41) (63 / 65)
      (16 / 65) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ψ, φ, hψ, hφ, ?_, ?_, ?_⟩
  · rw [hd]; norm_num
  · rw [hf]; norm_num
  · rw [hd] at hgap
    rw [hf] at hgap ⊢
    have : (162955 : ℝ) / (2 : ℝ) ^ 28 ≤
        1 * ((63 / 65 - 40 / 41) ^ 2 + (16 / 65 - 9 / 41) ^ 2) := by norm_num
    linarith

#verify_clean ideal_unique_at_point
#verify_clean ehTail_point
#verify_clean paper_point_sharp_margin
#verify_clean paper_point_useful_mass
#verify_clean paper_point_expected_runs
#verify_clean recoverAny_at_point
#verify_clean paper_point_success_fault
#verify_clean g25_value_useful
#verify_clean paper_point_expected_runs_fault
#verify_clean linear_count_not_implied_at_point
#print axioms linear_count_not_implied_at_point

end FormalRV.Audit.Gidney2025.PaperPointMultiRun
