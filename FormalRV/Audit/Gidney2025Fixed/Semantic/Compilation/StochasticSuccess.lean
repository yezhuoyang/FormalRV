import FormalRV.Audit.Gidney2025Fixed.Semantic.Validation.PointSuccess
import FormalRV.Descent.Passes.Noise.StochasticValue

/-!
# Gidney2025Fixed under independent stochastic faults: the success bound at the `s = 1` point

`Validation/PointSuccess.point_success_fault`: every realisation of the compiled artifact whose
locations' fault budget `Σ q/(1 − q)` is at most `Λ` recovers the logarithm with probability at
least `exp(−Λ)·(0.887 − 2·10⁻⁹·32)`, under the paper's Assumption 2 for the recoverable event.
This file bounds `Λ` for the System row of the point and evaluates the bound:

* `gf_budget`: the locations below, at the rates below, give `Λ ≤ 0.129`;
* `gf_value`: then a run recovers with probability at least `0.7796` (`success_at_point`), so
  at most `1.2828` runs are expected (Gidney2025's `expected_runs_printed`).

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

* `1,198,345,224,467,088` hot block-rounds: the program's 424 hot blocks (`top − m`) for the System row's
  runtime, `2,826,285,906,761,919 ns` (the VM-validated listing, strict mode), in rounds of the
  paper's `1 µs` cycle, rounded up (the listing's own round is `1,075 ns`, so this over-counts);
* `45,220,574,508,192` cold block-rounds: its 16 yoked blocks for the same time;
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

/-! ## Λ at the System row of the point -/

/-- The rate caps of the System row's locations: hot and cold block-rounds, CCZ-type and `|T>`
states, logical measurements and `|Y+>` preparations. -/
noncomputable def gfCaps : List ℝ :=
  capsOf [(1198345224467088, gfRateHot), (45220574508192, gfRateCold), (3186566451, gfRateCCZ),
    (2849, gfRateT), (800418067999, gfRateL)]

/-- Every rate cap of the System row's locations lies in `[0, 1)`. -/
theorem gf_caps_mem : ∀ c ∈ gfCaps, 0 ≤ c ∧ c < 1 :=
  capsOf_mem (by norm_num [gfRateHot, gfRateCold, gfRateCCZ, gfRateT, gfRateL])

/-- **The budget of the System row's locations** is at most `0.129`. -/
theorem gf_budget : (gfCaps.map (fun q ↦ q / (1 - q))).sum ≤ 129 / 1000 := by
  rw [gfCaps, capsOf_budget]; norm_num [gfRateHot, gfRateCold, gfRateCCZ, gfRateT, gfRateL]

/-- `exp(0.129) ≤ 1.1377`. -/
theorem exp_lambda_le : Real.exp (129 / 1000) ≤ 11377 / 10000 :=
  exp_le_of_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- **The bound at the point**: `exp(−0.129) · s ≥ 0.7796` for a noiseless bound
`s ≥ 0.887 − 2·10⁻⁹·32`. -/
theorem gf_value (s : ℝ) (hs : 887 / 1000 - 2 / 10 ^ 9 * 32 ≤ s) :
    (7796 / 10 ^ 4 : ℝ) ≤ Real.exp (-(129 / 1000)) * s :=
  le_exp_neg_mul_of_exp_le exp_lambda_le (by norm_num) (by norm_num) hs

/-- ★★★★★ **The success probability at the Gidney2025Fixed point.** Under the paper's Assumption 2
for the recoverable event, every realisation of the compiled artifact whose locations' fault budget
is at most `0.129` (`gf_budget`: the System row at the rates above) recovers the logarithm with
probability at least `0.7796` per run, from every admitted input. -/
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
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 129 / 1000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") trow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (7796 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) (recPred (2 ^ 1030) (2 ^ 1006))).re :=
  (gf_value _ le_rfl).trans (point_success_fault hA2 D Bmax Rmax ab mb ma n hdata hD hA' hR hM hadm
    f F' sites r hfit hsites hrec N qs hN hlt _ hΛ ρ hvρ ha hcl)

#verify_clean rate_hot_law
#verify_clean rate_cold_law
#verify_clean rate_L_law
#verify_clean gf_caps_mem
#verify_clean gf_budget
#verify_clean exp_lambda_le
#verify_clean gf_value
#verify_clean success_at_point

end FormalRV.Audit.Gidney2025Fixed.Compilation
