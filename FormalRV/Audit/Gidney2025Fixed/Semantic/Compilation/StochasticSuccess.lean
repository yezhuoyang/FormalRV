import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.PointSuccess

/-!
# Gidney2025Fixed under independent stochastic faults: the success bound at the `s = 1` point

`Validation/PointSuccess.point_success_fault`: every realisation of the compiled artifact whose
locations' fault budget `Σ q/(1 − q)` is at most `Λ` recovers the logarithm with probability at
least `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`, under the paper's Assumption 2 for the recoverable event.
This file bounds `Λ` for the System row of the point and evaluates the bound:

* `gf_budget`: the locations below, at the rates below, give `Λ ≤ 0.1263`;
* `gf_value`: then a run recovers with probability at least `0.7817` (`success_at_point`), so
  at most `1.2793` runs are expected (Gidney2025's `expected_runs_printed`).

## The rates: Gidney 2025's, extrapolated to the larger distances

* a hot `d = 27` surface block for one round: `10⁻¹⁶` (`rate_hot_law`). Gidney 2025 targets
  `10⁻¹⁵` per logical qubit round at `d = 25` (Sec. 3.2). One tenth per two more units of
  distance is the suppression of GE2021's law `0.1·(100p)^{(d+1)/2}` at `p = 10⁻³`, and less than
  the paper's own storage fit (Fig. 6: a suppression gain of 3.5 per unit of patch diameter, 12
  per two);
* a cold `[[48841, 194, 52]]` block for one round: `194·10⁻¹⁵ / 2500` (`rate_cold_law`). The paper's
  target for its 2D-yoked cold storage is `10⁻¹⁵` per logical qubit round, so the audit charges its
  194-qubit inner-distance-11 block `194·10⁻¹⁵`. One fiftieth per unit of inner diameter is less
  than the paper's fit for 2D-yoked storage (Fig. 6: a gain of 150);
* a logical measurement or `|Y+>` preparation: its 27 rounds at the hot rate (`rate_L_law`);
* a CCZ-type state at `10⁻¹²` and a `|T>` state at `10⁻⁷`: the paper's, unchanged.

## The locations (stated inputs, not proved here)

* `1,171,861,854,894,856` hot block-rounds: the program's 424 hot blocks (`top − m`) for the System row's
  runtime, `2,763,825,129,468,018 ns` (the VM-validated listing, strict mode), in rounds of the
  paper's `1 µs` cycle, rounded up (the listing's own round is `1,075 ns`, so this over-counts);
* `44,221,202,071,504` cold block-rounds: its 16 yoked blocks for the same time;
* `3,186,566,451` CCZ-type states and `2,849` `|T>` states, the `.qppm`'s printed `N_T` at the point;
* `800,418,067,999` logical measurements and `|Y+>` preparations, the printed `N_L`
  (`export_hierarchy --state-counts`, md5 `d9deeb12f7ac6352f085c112b5dfaa26` of the joined `.qppm`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025Fixed.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.Audit.Gidney2025Fixed.PointTables (pctx params)
open FormalRV.Audit.Gidney2025Fixed.PointSuccess (uS aenvS point_success_fault)

/-! ## The rates -/

/-- One round of a hot `d = 27` surface block. -/
noncomputable def gfRateHot : ℝ := 1 / 10 ^ 16

/-- ★ Gidney 2025's `10⁻¹⁵` at `d = 25`, one tenth per two more units of distance. -/
theorem rate_hot_law : gfRateHot = (1 / 10 ^ 15) * (1 / 10) ^ ((27 - 25) / 2) := by
  unfold gfRateHot; norm_num

/-- One round of a cold `[[48841, 194, 52]]` block (inner distance 13). -/
noncomputable def gfRateCold : ℝ := 194 / 10 ^ 15 / 2500

/-- ★ Gidney 2025's `194·10⁻¹⁵` for its inner-distance-11 block, one fiftieth per unit of inner
distance. -/
theorem rate_cold_law : gfRateCold = (194 / 10 ^ 15) * (1 / 50) ^ (13 - 11) := by
  unfold gfRateCold; norm_num

/-- One logical measurement or `|Y+>` preparation: `d = 27` rounds at the hot rate. -/
noncomputable def gfRateL : ℝ := 27 / 10 ^ 16

theorem rate_L_law : gfRateL = 27 * gfRateHot := by
  unfold gfRateL gfRateHot; norm_num

/-- One CCZ-type state, the paper's. -/
noncomputable def gfRateCCZ : ℝ := 1 / 10 ^ 12

/-- One `|T>` state, the paper's. -/
noncomputable def gfRateT : ℝ := 1 / 10 ^ 7

/-! ## Λ at a System row -/

/-- The rate caps of a System row's locations at the rates above: `hot` hot and `cold` cold
block-rounds, `ccz` CCZ-type and `t` `|T>` states, `l` logical measurements and `|Y+>`
preparations. -/
noncomputable def capsOf (hot cold ccz t l : Nat) : List ℝ :=
  List.replicate hot gfRateHot ++
    List.replicate cold gfRateCold ++
    List.replicate ccz gfRateCCZ ++
    List.replicate t gfRateT ++
    List.replicate l gfRateL

theorem caps_mem (hot cold ccz t l : Nat) : ∀ c ∈ capsOf hot cold ccz t l, 0 ≤ c ∧ c < 1 := by
  intro c hc
  simp only [capsOf, List.mem_append, List.mem_replicate] at hc
  rcases hc with (((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · unfold gfRateHot; norm_num
  · unfold gfRateCold; norm_num
  · unfold gfRateCCZ; norm_num
  · unfold gfRateT; norm_num
  · unfold gfRateL; norm_num

/-- The budget `Σ q/(1 − q)` of a System row's locations. -/
theorem caps_budget (hot cold ccz t l : Nat) :
    ((capsOf hot cold ccz t l).map (fun q ↦ q / (1 - q))).sum =
      hot * (gfRateHot / (1 - gfRateHot)) + cold * (gfRateCold / (1 - gfRateCold)) +
        ccz * (gfRateCCZ / (1 - gfRateCCZ)) + t * (gfRateT / (1 - gfRateT)) +
        l * (gfRateL / (1 - gfRateL)) := by
  rw [capsOf, List.map_append, List.map_append, List.map_append, List.map_append,
    List.sum_append, List.sum_append, List.sum_append, List.sum_append, budget_replicate,
    budget_replicate, budget_replicate, budget_replicate, budget_replicate]

/-- `exp x` for `0 ≤ x ≤ 1` is at most its Taylor sum to degree 9 and the remainder bound. -/
theorem exp_le_of (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : ∑ i ∈ Finset.range 10, x ^ i / (Nat.factorial i : ℝ) +
      x ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℝ))) ≤ y) :
    Real.exp x ≤ y := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 10) (by norm_num)
  rw [abs_of_nonneg hx0] at hb
  have hb2 := (abs_le.mp hb).2
  push_cast at hb2 h ⊢
  linarith

/-- A run's success bound `exp(−Λ)·s ≥ v` for a noiseless bound `s ≥ 0.887 − 2·10⁻⁹·32`, from
`exp Λ ≤ e` and `v·e ≤ 0.887 − 2·10⁻⁹·32`. -/
theorem value_of (Λ e v : ℝ) (he : Real.exp Λ ≤ e) (hv0 : 0 ≤ v)
    (hv : v * e ≤ 887 / 1000 - 2 / 10 ^ 9 * 32) (s : ℝ) (hs : 887 / 1000 - 2 / 10 ^ 9 * 32 ≤ s) :
    v ≤ Real.exp (-Λ) * s := by
  have hpos : 0 < Real.exp Λ := Real.exp_pos _
  have hK : v ≤ (887 / 1000 - 2 / 10 ^ 9 * 32) * (Real.exp Λ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc v * Real.exp Λ ≤ v * e := mul_le_mul_of_nonneg_left he hv0
      _ ≤ _ := hv
  rw [Real.exp_neg]
  calc v ≤ (887 / 1000 - 2 / 10 ^ 9 * 32) * (Real.exp Λ)⁻¹ := hK
    _ ≤ (Real.exp Λ)⁻¹ * s := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpos.le)

/-! ## Λ at the System row of the point -/

/-- The rate caps of the System row's locations. -/
noncomputable def gfCaps : List ℝ := capsOf 1171861854894856 44221202071504 3186566451 2849 800418067999

theorem gf_caps_mem : ∀ c ∈ gfCaps, 0 ≤ c ∧ c < 1 := caps_mem _ _ _ _ _

/-- ★ **The budget of the System row's locations** is at most `0.1263`. -/
theorem gf_budget : (gfCaps.map (fun q ↦ q / (1 - q))).sum ≤ 1263 / 10000 := by
  rw [gfCaps, caps_budget]
  unfold gfRateHot gfRateCold gfRateCCZ gfRateT gfRateL
  norm_num

/-- `exp(0.1263) ≤ 1.1347`. -/
theorem exp_lambda_le : Real.exp (1263 / 10000) ≤ 11347 / 10000 :=
  exp_le_of _ _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- ★★ **The bound at the point**: `exp(−0.1263) · s ≥ 0.7817` for a noiseless bound
`s ≥ 0.887 − 2·10⁻⁹·32`. -/
theorem gf_value (s : ℝ) (hs : 887 / 1000 - 2 / 10 ^ 9 * 32 ≤ s) :
    (7817 / 10 ^ 4 : ℝ) ≤ Real.exp (-(1263 / 10000)) * s :=
  value_of _ _ _ exp_lambda_le (by norm_num) (by norm_num) s hs

/-- ★★★★★ **The success probability at the Gidney2025Fixed point.** Under the paper's Assumption 2
for the recoverable event, every realisation of the compiled artifact whose locations' fault budget
is at most `0.1263` (`gf_budget`: the System row at the rates above) recovers the logarithm with
probability at least `0.7817` per run, from every admitted input. -/
theorem success_at_point
    (hA2 : Assumption2On (recEv (2 ^ 1030) (2 ^ 1006) uS) uS)
    (D Bmax Rmax ab mb ma n : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenvS
      (admitCallB g25SourceGadgets D aenvS (synthOKB D aenvS) n) (synthOKB D aenvS) params 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) g25Artifact.gadgets f F' aenvS ab mb ma params
      g25Artifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) g25Artifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      g25Artifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 1263 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") trow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (7817 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) (recPred (2 ^ 1030) (2 ^ 1006))).re :=
  (gf_value _ le_rfl).trans (point_success_fault hA2 D Bmax Rmax ab mb ma n hdata hD hA' hR hM hadm
    f F' sites r hfit hsites hrec N qs hN hlt _ hΛ ρ hvρ ha hcl)

#verify_clean rate_hot_law
#verify_clean rate_cold_law
#verify_clean rate_L_law
#verify_clean caps_mem
#verify_clean exp_le_of
#verify_clean value_of
#verify_clean gf_caps_mem
#verify_clean gf_budget
#verify_clean exp_lambda_le
#verify_clean gf_value
#verify_clean success_at_point

end FormalRV.Audit.Gidney2025Fixed.Compilation
