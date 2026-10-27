import FormalRV.Audit.Gidney2025.Semantic.Compilation.PrintedSpec
import FormalRV.Descent.Passes.Noise.LocatedStochastic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `Gidney2025.qppm` under independent stochastic faults: a success bound that stays positive

The printed row's outcome is `Pr[ ehGoodPair(…) ∧ c[cb, cb + mx) ≠ 0 ] ≥ 1/8 − E − L`, `E` the
phase-gradient preparation's synthesis budget and `L` the located logical error.  Once `L`
exceeds `1/8 − E` the row proves nothing.  Under independent stochastic faults
(`Descent/Passes/LocatedStochastic.lean`: each location of the run, whatever happened before it,
runs as intended with probability at least `1 − q`), every realisation of the artifact whose
locations' budget `Σ q/(1 − q)` is at most `Λ` satisfies

    Pr[ ehGoodPair(…) ∧ c[cb, cb + mx) ≠ 0 ]  ≥  exp(−Λ) · (1/8 − E)

(`success_probability_printed`, `success_probability_fault`).  The approximation error `E` is
subtracted and the logical error multiplies.  The artifact states these obligations itself, in its `noise` block (`faults`, `success`,
`shots`; `QParamSpecPPM/Surface/NoiseSurface.lean`): `fault_clauses` shows the printed lines are the
row's, `success_probability_printed` proves the `success` line, and `expected_runs_printed` the
`shots` line (`Descent/Passes/LocatedStochastic.lean`, `expected_runs_le`).
  The paper's Assumption 2 and the instance's numeric margin remain hypotheses, as in
`artifact_meets_printed_spec`.  The event supplies one useful sample of the paper's multi-sample
recovery; its reciprocal is not a number of factoring attempts.

The proof composes `artifact_meets_printed_spec` at zero rates for the ideal run (a located
realisation because the artifact passes the located checker: `artifact_checked`,
`locatedGround_ideal`), the row's outcome clause, and `fault_event_ge`.

The shot count is proved here, at the `.qppm` layer: the layers below are assumed to realise its
rates and supply only the time of an attempt.  At the paper's published rates, over the `.qppm`'s
own locations and its idle locations for the System row's time, `g25_budget` and `g25_value` give
the useful-pair event a probability of at least `0.0424` per run.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation

open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed

/-- The row's context with the rates set to zero, the printed counts, and no idle location. -/
noncomputable def zeroCtx (F : Nat) (u : String → Nat) (c : Ctx) : Ctx :=
  withLoc c 0 0 0 (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nL)
    (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nT) ((0 : Nat) : ℂ)

/-- ★ **The printed fault-free obligations are the row's.**  The noise block's `faults` line is the
paper fault model; its `success` line keeps the row's outcome less its logical-error term (`1/8`
less the synthesis budget), multiplied by `exp(−Λ)`; its `shots` line's bound is that same bound. -/
theorem fault_clauses :
    g25Noise.faults = some NoiseSurface.paperFaults ∧
      g25Noise.success = some (widen gradBound trow.outcomes) ∧
      g25Noise.shots = some (.sub ((SExpr.lit 1).div (SExpr.lit 8)) gradBound) :=
  ⟨rfl, rfl, rfl⟩

/-- The printed `success` line, unfolded: `Pr[ useful pair ] ≥ exp(−Λ)·(1/8 − E)`. -/
theorem success_line :
    g25Noise.success = some (.prPred tPred .ge (.sub ((SExpr.lit 1).div (SExpr.lit 8)) gradBound)) := by
  rw [fault_clauses.2.1, t_outcomes]; rfl

/-- ★★★★★★★ **The printed `success` line of `Gidney2025.qppm`, proved.**  Under the hypotheses of
`artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of the artifact with
stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the event `P` of the
printed line `Pr[ P ]  ≥  exp(-Λ) * (b)` with probability at least `exp(−Λ)·b`, from every admitted
input; `b` is `1/8` less the printed synthesis budget. -/
theorem success_probability_printed
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hreq : SProp'.holds g25Row_defs (topFuel F u) c g25Row.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst g25Artifact.gadgets aenv f₀ env g25Artifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
      g25Artifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds g25Row_defs (topFuel F u) (zeroCtx F u c) (u "dim") g25Row.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ)
    (P : SProp') (b : SExpr) (hP : g25Noise.success = some (.prPred P .ge b)) :
    Real.exp (-Λ) * (SExpr.evalF g25Row_defs (topFuel F u) (zeroCtx F u c) b).re ≤
      (eventProb g25Row_defs (topFuel F u) (zeroCtx F u c) (u "dim") (N ρ) P).re := by
  rw [success_line] at hP
  cases hP
  have hmeet := artifact_meets_printed_spec F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv
    hreq hA2 hmargin hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM
  obtain ⟨⟨actual, hden⟩, hrow⟩ := hmeet.2 f F' sites r hfit hsites hrec
  have hreq' := hreq
  rw [row_clauses.1, row_defs] at hreq'
  have hok := artifact_checked F c u aenv env hu hv hreq' D Bmax Rmax ab mb ma hdata hD hA hR hM
    f F' sites r hfit hsites hrec
  -- the ideal run, at zero rates, meets the printed row
  have hrs0 : (⟨0, 0, 0⟩ : LocRates).Nonneg := ⟨le_rfl, le_rfl, le_rfl⟩
  have hrow0 : LocatedRow g25Row g25Row_defs (topFuel F u) (zeroCtx F u c) (u "dim") D
      (pool ma mb (mb + r)) g25Row_traceNormError (c_eval actual) :=
    hrow ⟨0, 0, 0⟩ hrs0 0 (c_eval actual) (locatedGround_ideal hrs0 hden hok).1
  have h2 := (hrow0.2.2 ρ hvρ ha hcl).2
  rw [row_clauses.2.2.2.2, t_outcomes] at h2
  simp only [widen, widenCmp, outcomesHolds, CmpOp.relR] at h2
  have hL0 : (SExpr.evalF g25Row_defs (topFuel F u) (zeroCtx F u c) lsumE).re = 0 :=
    lsumE_zero g25Row_defs (topFuel F u) c _ _ _
  rw [evalF_sub_any (b := lsumE), Complex.sub_re, hL0, sub_zero] at h2
  have hsucc := h2
  -- the event is read on a record window inside the device
  have N0 := top_num _ c u hu hreq'
  have hd := outcomes_on_data (topFuel F u) c u D hu hrb (by have := N0.mx1; omega)
    (by have := N0.g2; omega) (by have := N0.recs; have := N0.recTop; omega)
  obtain ⟨hde, -, -, hfo⟩ := noise_fresh
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nL)
    (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nT) ((0 : Nat) : ℂ)
  have hd0 := (outcomesOnData_congr g25Row_defs locNames hde (topFuel F u) (zeroCtx F u c) c
    hagree D _ hfo).mpr (by rw [row_defs]; exact hd)
  rw [t_outcomes] at hd0
  have hw0 : (zeroCtx F u c).recBase + eventWidth g25Row_defs (topFuel F u) (zeroCtx F u c) tPred
      ≤ D := hd0
  have hwd : (zeroCtx F u c).recBase + eventWidth g25Row_defs (topFuel F u) (zeroCtx F u c) tPred
      ≤ u "dim" := by omega
  exact fault_event_ge hden hN hlt Λ hΛ g25Row_defs (topFuel F u) (zeroCtx F u c) tPred hwd ρ
    hvρ.1 _ hsucc


/-- ★★★★★★★ **`Gidney2025.qppm` under independent stochastic faults.**  Under the hypotheses of
`artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of the artifact with
stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the useful-pair event
with probability at least `exp(−Λ) · (1/8 − E)`, `E` the printed synthesis budget, from every
admitted input. -/
theorem success_probability_fault
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hreq : SProp'.holds g25Row_defs (topFuel F u) c g25Row.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst g25Artifact.gadgets aenv f₀ env g25Artifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
      g25Artifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds g25Row_defs (topFuel F u) (zeroCtx F u c) (u "dim") g25Row.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) *
        (1 / 8 - (SExpr.evalF g25Row_defs (topFuel F u) (zeroCtx F u c) gradBound).re) ≤
      (eventProb g25Row_defs (topFuel F u) (zeroCtx F u c) (u "dim") (N ρ) tPred).re := by
  have h := success_probability_printed F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hreq hA2 hmargin hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl _ _ success_line
  rwa [evalF_sub_any, Complex.sub_re, evalF_one_eighth'] at h

/-- ★★ **The printed `shots` line of `Gidney2025.qppm`, proved.**  If every run, whatever
happened in the runs before it, misses the useful pair with probability at most `1 − exp(−Λ)·b`,
`b` the printed bound (as `success_probability_printed` gives every run of the artifact under
faults of budget `Λ`), the expected number of runs up to the first useful pair is at most
`1 / (exp(−Λ)·b)`. -/
theorem expected_runs_printed (F : Nat) (u : String → Nat) (c : Ctx) (Λ : ℝ) (b : SExpr)
    (_hb : g25Noise.shots = some b)
    (hpos : 0 < (SExpr.evalF g25Row_defs (topFuel F u) (zeroCtx F u c) b).re) (fail : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤
      1 - Real.exp (-Λ) * (SExpr.evalF g25Row_defs (topFuel F u) (zeroCtx F u c) b).re) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤
        1 / (Real.exp (-Λ) * (SExpr.evalF g25Row_defs (topFuel F u) (zeroCtx F u c) b).re) :=
  expected_runs_le Λ _ hpos fail h0 hfail

/-! ## The bound at Gidney 2025's published rates

`g25_budget` and `g25_value` are arithmetic on stated inputs, not proved here.  The shot count is
proved at the `.qppm` layer: its locations are the installed `.qppm`'s, at the paper's published
rates, as `compiler/analysis/system_sensitivity/shot_count.ml` reads them
(`export_hierarchy.exe --expected-attempts`).  The layers below are assumed to realise these rates
and supply only the time of an attempt; here, that of the System row, the written deadline
`606,236,849,758,682 ns` = 7.02 days of the strict-mode listing
(`Resource/Reports/HierarchicalRuntime/Gidney2025.system.json`):
* the `.qppm`'s printed counts: `N_L = 188,188,714,982` logical measurements and `|Y+>`
  preparations, each one logical measurement's `d = 25` rounds at the memory rate, `25·10⁻¹⁵`;
  `809,082,306` CCZ-type states (`|CCZ>` or `|AutoCCZ>`, one per Toffoli) at `10⁻¹²`
  (`28·(10⁻⁷)²`); and `2,849` `|T>` states at `10⁻⁷`, the synthesized rotations'.  Every Toffoli of
  the program takes one CCZ-type state since `S-ACCX-OPEN` (`docs/design/CCZ_SELECTION_PASS.md`
  §8.16); before it, the `11,999,380` Toffolis of `gidneyFirst` were seven-`T` bodies, `83,995,660`
  `|T>` states, and `Λ` was `9.4862`;
* its idle locations `N_I = V`, one logical carrier for one round of the paper's `1 µs` cycle: the
  program's `415` hot surface blocks for the attempt, `251,588,292,649,854` rounds at `10⁻¹⁵`
  (Sec. 3.2), and its `7` cold `[[34969, 194, 44]]` blocks, `4,243,657,948,311` rounds at
  `194·10⁻¹⁵` (the paper's per-logical-qubit target for its 430-qubit cold code, assumed for this
  360-qubit one).
The noiseless bound is `1/8 − E ≥ 0.1249999` (`E ≤ 32 · 2·10⁻⁹` at the paper point's
`gradBits = 32`).  With these, `success_probability_printed` at `Λ = 1.0807` gives the useful-pair
event a probability of at least `0.0424` per run (`g25_value`), so at most `23.6` runs are expected
per useful pair (`expected_runs_printed`).  The cold blocks' rounds are `0.823` of `Λ`, the hot
blocks' `0.252`. -/

noncomputable def g25RateHot : ℝ := 1 / 10 ^ 15
noncomputable def g25RateCold : ℝ := 194 / 10 ^ 15
noncomputable def g25RateCCZ : ℝ := 1 / 10 ^ 12
noncomputable def g25RateT : ℝ := 1 / 10 ^ 7
/-- One logical measurement or `|Y+>` preparation: `d = 25` rounds at the memory rate. -/
noncomputable def g25RateL : ℝ := 25 / 10 ^ 15

/-- The rate caps of the `.qppm`'s locations over the System row's time. -/
noncomputable def g25Caps : List ℝ :=
  List.replicate 251588292649854 g25RateHot ++
    List.replicate 4243657948311 g25RateCold ++
    List.replicate 809082306 g25RateCCZ ++
    List.replicate 2849 g25RateT ++
    List.replicate 188188714982 g25RateL

theorem g25_caps_mem : ∀ c ∈ g25Caps, 0 ≤ c ∧ c < 1 := by
  intro c hc
  simp only [g25Caps, List.mem_append, List.mem_replicate] at hc
  rcases hc with (((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · unfold g25RateHot; norm_num
  · unfold g25RateCold; norm_num
  · unfold g25RateCCZ; norm_num
  · unfold g25RateT; norm_num
  · unfold g25RateL; norm_num

/-- ★ **The budget of the `.qppm`'s locations** is at most `1.0807`. -/
theorem g25_budget : (g25Caps.map (fun q ↦ q / (1 - q))).sum ≤ 10807 / 10000 := by
  rw [g25Caps, List.map_append, List.map_append, List.map_append, List.map_append,
    List.sum_append, List.sum_append, List.sum_append, List.sum_append, budget_replicate,
    budget_replicate, budget_replicate, budget_replicate, budget_replicate]
  unfold g25RateHot g25RateCold g25RateCCZ g25RateT g25RateL
  norm_num

/-- `exp(0.0807) ≤ 1.0841`. -/
theorem exp_807_le : Real.exp (807 / 10000) ≤ 10841 / 10000 := by
  have hb := Real.exp_bound (x := 807 / 10000) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (n := 10) (by norm_num)
  have hb2 := (abs_le.mp hb).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb2
  linarith

/-- ★★ **The bound at the published rates**: `exp(−1.0807) · s ≥ 0.0424` for a noiseless bound
`s ≥ 0.1249999`. -/
theorem g25_value (s : ℝ) (hs : 1249999 / 10000000 ≤ s) :
    (424 : ℝ) / 10 ^ 4 ≤ Real.exp (-(10807 / 10000)) * s := by
  have hpos : 0 < Real.exp (10807 / 10000) := Real.exp_pos _
  have hE : Real.exp (10807 / 10000) ≤ 2.7182818286 * (10841 / 10000) := by
    have e : Real.exp (10807 / 10000) = Real.exp 1 * Real.exp (807 / 10000) := by
      rw [← Real.exp_add]; norm_num
    rw [e]
    exact mul_le_mul Real.exp_one_lt_d9.le exp_807_le (Real.exp_pos _).le (by norm_num)
  have hK : (424 : ℝ) / 10 ^ 4 ≤ 1249999 / 10000000 * (Real.exp (10807 / 10000))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc (424 : ℝ) / 10 ^ 4 * Real.exp (10807 / 10000)
        ≤ 424 / 10 ^ 4 * (2.7182818286 * (10841 / 10000)) :=
          mul_le_mul_of_nonneg_left hE (by norm_num)
      _ ≤ 1249999 / 10000000 := by norm_num
  rw [Real.exp_neg]
  calc (424 : ℝ) / 10 ^ 4 ≤ 1249999 / 10000000 * (Real.exp (10807 / 10000))⁻¹ := hK
    _ ≤ (Real.exp (10807 / 10000))⁻¹ * s := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpos.le)

#verify_clean fault_clauses
#verify_clean success_probability_printed
#verify_clean expected_runs_printed
#verify_clean success_probability_fault
#verify_clean g25_caps_mem
#verify_clean g25_budget
#verify_clean exp_807_le
#verify_clean g25_value

end FormalRV.Audit.Gidney2025.Compilation
