import FormalRV.Audit.GidneyEkera2021Fixed.Semantic.Compilation.ArtifactIsGE
import FormalRV.Audit.GidneyEkera2021Fixed.Semantic.Validation.PointRequires
import FormalRV.Descent.Passes.BitReadoutBound

/-!
# GidneyEkera2021Fixed under independent stochastic faults: the success bound at the point

`GE2021Fixed.qppm` is GE2021's artifact (`ArtifactIsGE`), so GE2021's
`Compilation.success_probability_fault` holds for it: under independent stochastic faults every
realisation of the artifact whose locations' budget `Σ q/(1 − q)` is at most `Λ` recovers with
probability at least `exp(−Λ)·(1 − ehTail − 2^{−ehB} − E)`, `E` the printed synthesis budget.
This file evaluates that bound at the GidneyEkera2021Fixed point, with no numeric premise:

* `noiseless_at_point`: `1 − ehTail(1003, 1023, 2^1030, 2^1006) − 2^{−8} − 3029·3·(29·10⁻⁹ + 2⁻²⁸)
  ≥ 0.9916`;
* `printed_budget_at_point`: with the context's `synthEps` the certified per-depth error, the
  printed `E` of the bit-serial readout is at most `3029·3·(29·10⁻⁹ + 2⁻²⁸)`
  (`Descent/Passes/BitReadoutBound`);
* `fx_budget`, `fx_value`: the locations at the rates below give `Λ ≤ 0.050992`, and then the run
  recovers with probability at least `0.9423` (`success_at_point`), so at most `1.0613` runs are
  expected (GE2021's `expected_runs_printed`).

## The rates: GE2021's own laws at `d = 31`

The rates are GE2021's estimator's (`anc/estimate_costs.py`, physical error `p = 10⁻³`), evaluated at
the distance GidneyEkera2021Fixed is lowered at instead of `27`:
* a `d × d × 1` cell (one block for one round) at `0.1·(100p)^{(d+1)/2} = 10⁻¹⁷` (`rate_block_law`;
  GE2021's `geRateBlock` is the same law at `d = 27`, `10⁻¹⁵`);
* a logical measurement or `|Y+>` preparation at its `d = 31` rounds (`rate_L_law`);
* a CCZ-type or `|T>` state at the two-level factory's output error with level distances
  `(d₁, d₂) = (17, 31)`: `compute_distillation_error`'s `L0 = p + 100·0.1·(100p)^{(⌊d₁/2⌋+1)/2}`,
  `L1 = 35·L0³ + 1100·0.1·(100p)^{(d₁+1)/2}`, `L2 = 1000·0.1·(100p)^{(d₂+1)/2} + 28·L1²`, at most
  `1.02·10⁻¹²` (`factory_law`; at `(15, 27)` the same formula gives GE2021's `5.4323·10⁻¹¹`). The
  factory's footprint at these distances is GE2021's `logical_factory_dimensions`, 13 × 7 tiles,
  and its CCZ time `5·d₂` cycles: the machine's factory contracts (`Resource/Inputs`).

## The locations (stated inputs, not proved here)

* `4,332,064,071,480,509` block-rounds: the program's `10,283` `d = 31` blocks (`ctrl + 1` at the
  point) for the System row's runtime, `421,284,068,022,944 ns` (the VM-validated listing,
  `Resource/Reports/HierarchicalRuntime/GE2021Fixed.system.json`), in rounds of the paper's `1 µs`
  cycle (the listing's own round is `1,075 ns`, so this over-counts);
* `6,908,051,520` CCZ-type states (one `|AutoCCZ>` per Toffoli) and `25,606,545` `|T>` states,
  the `.qppm`'s printed `N_T` at the point (`export_hierarchy --state-counts`);
* `1,930,183,217,726` logical measurements and `|Y+>` preparations, the printed `N_L`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021Fixed.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.QParamSpec.BasisRail (toN_cast)
open FormalRV.Audit.GidneyEkera2021.Compilation (zeroCtx success_probability_fault readBound
  row_clauses)

/-! ## The rates -/

/-- One block-round of a `d = 31` surface block. -/
noncomputable def fxRateBlock : ℝ := 1 / 10 ^ 17

/-- ★ GE2021's per-cell law `0.1·(100p)^{(d+1)/2}` at `p = 10⁻³`, `d = 31`. -/
theorem rate_block_law : fxRateBlock = (1 / 10) * (100 * (1 / 1000 : ℝ)) ^ ((31 + 1) / 2) := by
  unfold fxRateBlock; norm_num

/-- One logical measurement or `|Y+>` preparation: `d = 31` rounds at the memory rate. -/
noncomputable def fxRateL : ℝ := 31 / 10 ^ 17

theorem rate_L_law : fxRateL = 31 * fxRateBlock := by
  unfold fxRateL fxRateBlock; norm_num

/-- GE2021's level-0 injection error at `d₁ = 17` (`⌊d₁/2⌋ = 8`, `(100p)^{9/2} = 10^{-4}/√10`). -/
noncomputable def fxL0 : ℝ := 1 / 1000 + 100 * (1 / 10) * ((1 / 10) ^ 4 * (1 / Real.sqrt 10))

/-- The level-1 (15-to-1) output error at `d₁ = 17`. -/
noncomputable def fxL1 : ℝ := 35 * fxL0 ^ 3 + 1100 * (1 / 10) * (1 / 10) ^ 9

/-- The level-2 (CCZ) output error at `d₂ = 31`. -/
noncomputable def fxL2 : ℝ := 1000 * (1 / 10) * (1 / 10) ^ 16 + 28 * fxL1 ^ 2

/-- One CCZ-type or `|T>` state. -/
noncomputable def fxRateMagic : ℝ := 102 / 10 ^ 14

/-- ★ **The factory's output error at `(d₁, d₂) = (17, 31)` is at most the charged rate.** -/
theorem factory_law : fxL2 ≤ fxRateMagic := by
  have h1 : Real.sqrt ((3162 / 1000) ^ 2) ≤ Real.sqrt 10 := Real.sqrt_le_sqrt (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h1
  have hinv : 1 / Real.sqrt 10 ≤ 1 / (3162 / 1000) :=
    one_div_le_one_div_of_le (by norm_num) h1
  have hpos : 0 ≤ 1 / Real.sqrt 10 := by positivity
  have h0 : fxL0 ≤ 1 / 1000 + 100 * (1 / 10) * ((1 / 10) ^ 4 * (1 / (3162 / 1000))) := by
    unfold fxL0; gcongr
  have h0' : 0 ≤ fxL0 := by unfold fxL0; positivity
  have h1' : fxL1 ≤ 35 * (1 / 1000 + 100 * (1 / 10) * ((1 / 10) ^ 4 * (1 / (3162 / 1000)))) ^ 3
      + 1100 * (1 / 10) * (1 / 10) ^ 9 := by
    unfold fxL1; gcongr
  have h1'' : 0 ≤ fxL1 := by unfold fxL1; positivity
  unfold fxL2 fxRateMagic
  calc 1000 * (1 / 10) * (1 / 10) ^ 16 + 28 * fxL1 ^ 2
      ≤ 1000 * (1 / 10) * (1 / 10) ^ 16 + 28 * (35 * (1 / 1000 + 100 * (1 / 10) *
          ((1 / 10) ^ 4 * (1 / (3162 / 1000)))) ^ 3 + 1100 * (1 / 10) * (1 / 10) ^ 9) ^ 2 := by
        gcongr
    _ ≤ 102 / 10 ^ 14 := by norm_num

/-! ## The noiseless part at the point -/

set_option exponentiation.threshold 5000 in
/-- The source part at the point: `1 − ehTail(1003, 1023, 2^1030, 2^1006) − 2^{−8} ≥ 0.9919`. -/
theorem source_at_point :
    (9919 / 10000 : ℝ) ≤ 1 - FormalRV.Shor.EkeraHastad.Recover.ehTail 1003 1023 (2 ^ 1030)
      (2 ^ 1006) - 1 / 2 ^ 8 := by
  simp only [FormalRV.Shor.EkeraHastad.Recover.ehTail]
  norm_num

/-- The certified bound on the printed synthesis budget is below `3·10⁻⁴`. -/
theorem synthesis_at_point : (3029 * (3 * (29 / 10 ^ 9 + 1 / 2 ^ 28)) : ℝ) ≤ 3 / 10 ^ 4 := by
  norm_num

set_option exponentiation.threshold 5000 in
/-- ★ **The exact part of the bound at the point**: `1 − ehTail(1003, 1023, 2^1030, 2^1006) − 2^{−8}`,
less the certified bound on the readout's synthesis budget, is at least `0.9916`. -/
theorem noiseless_at_point :
    (9916 / 10000 : ℝ) ≤ 1 - FormalRV.Shor.EkeraHastad.Recover.ehTail 1003 1023 (2 ^ 1030)
      (2 ^ 1006) - 1 / 2 ^ 8 - 3029 * (3 * (29 / 10 ^ 9 + 1 / 2 ^ 28)) := by
  simp only [FormalRV.Shor.EkeraHastad.Recover.ehTail]
  norm_num

/-- ★★ **The printed synthesis budget at the point is at most `3029·3·(29·10⁻⁹ + 2⁻²⁸)`**, with
the context's `synthEps` table the certified per-depth error. -/
theorem printed_budget_at_point (fuel : Nat) (c : Ctx)
    (hL : c.lookupVar "ehL" = ((1003 : ℕ) : ℂ)) (hA : c.lookupVar "nA" = ((2026 : ℕ) : ℂ))
    (de : DefEnv) (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k) :
    (SExpr.evalF de fuel c readBound).re ≤ 3029 * (3 * (29 / 10 ^ 9 + 1 / 2 ^ 28)) := by
  have hne : toN (SExpr.evalF de fuel c (.add (.var "ehL") (.var "nA"))) = 3029 := by
    rw [evalF_add_nat _ _ _ _ _ 1003 2026 (by rw [evalF_var_any, hL]) (by rw [evalF_var_any, hA]),
      toN_cast]
  have h := bitBound_le_cert de fuel c (.add (.var "ehL") (.var "nA")) 3029 2026 hne hA hsynEq
  exact_mod_cast h

/-! ## Λ at the System row, and the bound -/

/-- The rate caps of the System row's locations. -/
noncomputable def fxCaps : List ℝ :=
  List.replicate 4332064071480509 fxRateBlock ++
    List.replicate (6908051520 + 25606545) fxRateMagic ++
    List.replicate 1930183217726 fxRateL

theorem fx_caps_mem : ∀ c ∈ fxCaps, 0 ≤ c ∧ c < 1 := by
  intro c hc
  simp only [fxCaps, List.mem_append, List.mem_replicate] at hc
  rcases hc with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · unfold fxRateBlock; norm_num
  · unfold fxRateMagic; norm_num
  · unfold fxRateL; norm_num

/-- ★ **The budget of the System row's locations** is at most `0.050992`. -/
theorem fx_budget : (fxCaps.map (fun q ↦ q / (1 - q))).sum ≤ 50992 / 1000000 := by
  rw [fxCaps, List.map_append, List.map_append, List.sum_append, List.sum_append,
    budget_replicate, budget_replicate, budget_replicate]
  unfold fxRateBlock fxRateMagic fxRateL
  norm_num

/-- `exp(0.050992) ≤ 1.0523147`. -/
theorem exp_budget_le : Real.exp (50992 / 1000000) ≤ 10523147 / 10000000 := by
  have hb := Real.exp_bound (x := 50992 / 1000000) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (n := 10) (by norm_num)
  have hb2 := (abs_le.mp hb).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb2
  linarith

/-- ★★ **The bound at the point**: `exp(−0.050992) · s ≥ 0.9423` for a noiseless bound
`s ≥ 0.9916`. -/
theorem fx_value (s : ℝ) (hs : 9916 / 10000 ≤ s) :
    (9423 : ℝ) / 10 ^ 4 ≤ Real.exp (-(50992 / 1000000)) * s := by
  have hpos : 0 < Real.exp (50992 / 1000000) := Real.exp_pos _
  have hK : (9423 : ℝ) / 10 ^ 4 ≤ 9916 / 10000 * (Real.exp (50992 / 1000000))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc (9423 : ℝ) / 10 ^ 4 * Real.exp (50992 / 1000000)
        ≤ 9423 / 10 ^ 4 * (10523147 / 10000000) :=
          mul_le_mul_of_nonneg_left exp_budget_le (by norm_num)
      _ ≤ 9916 / 10000 := by norm_num
  rw [Real.exp_neg]
  calc (9423 : ℝ) / 10 ^ 4 ≤ 9916 / 10000 * (Real.exp (50992 / 1000000))⁻¹ := hK
    _ ≤ (Real.exp (50992 / 1000000))⁻¹ * s := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpos.le)

/-- ★★★★★★★ **The success probability at the GidneyEkera2021Fixed point.**  At GE2021's Ekerå–Håstad numbers
(`ℓ = 1003`, `m = 1023`, `A = 2^1030`, `r₀ = 2^1006`) with `ehB = 8`, and the context's `synthEps`
table the certified per-depth error, every realisation of `GE2021Fixed.qppm` whose locations' fault
budget is at most `0.050992` (`fx_budget`: the System row at the rates above) recovers the period's
lattice pair with probability at least `0.9423` per run. -/
theorem success_at_point
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, fxRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF fxRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds fxRow_defs (F + 6) c fxRow.requires)
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst fxArtifact.gadgets aenv f₀ env fxArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (hL : v "ehL" = 1003) (hM' : v "ehM" = 1023)
    (hA0 : v "ehA" = 2 ^ 1030) (hR0 : v "ehR0" = 2 ^ 1006) (hB0 : v "ehB" = 8)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) fxArtifact.gadgets f F' aenv ab mb ma env
      fxArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) fxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      fxArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 50992 / 1000000)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds fxRow_defs (F + 6) (zeroCtx F c) (v "dim") fxRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ) :
    (9423 : ℝ) / 10 ^ 4 ≤
      (eventProb fxRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ)
        FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent.eventRec).re := by
  rw [row_eq, row_defs_eq] at *
  rw [artifact_eq] at hfuel hfit hN
  have hreq' := hreq
  rw [row_clauses.1, FormalRV.Audit.GidneyEkera2021.Compilation.row_defs] at hreq'
  have Rq := GERunway.rw_req_of_requires F c v T tb hv hT hB hreq'
  have hnA : v "nA" = 2026 := by rw [Rq.nAeq, hL, hM']
  have h5 : 5 ≤ v "ehL" + v "ehM" := by rw [hL, hM']; norm_num
  have hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re := fun k ↦ (hsynEq k).ge
  have h := success_probability_fault F env [] aenv c v T tb hv hargs hrecord hTT hTB hT hB hreq
    hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec N qs
    hN hlt _ hΛ ρ hvρ ha hcl h5
  -- the printed synthesis budget, read in the row's zero-rate context
  have hagree := withLoc_agree c 0 0 0
    (SExpr.evalF FormalRV.Audit.GidneyEkera2021.Compilation.geNoise.defs (F + 6) c
      FormalRV.Audit.GidneyEkera2021.Compilation.geNoise.nL)
    (SExpr.evalF FormalRV.Audit.GidneyEkera2021.Compilation.geNoise.defs (F + 6) c
      FormalRV.Audit.GidneyEkera2021.Compilation.geNoise.nT) ((0 : Nat) : ℂ)
  have hlook : ∀ s, s ∉ locNames → (zeroCtx F c).lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  have harr : ∀ k, (zeroCtx F c).lookupArr "synthEps" k = c.lookupArr "synthEps" k := by
    intro k
    simp only [Ctx.lookupArr, zeroCtx, hagree.arrs]
  have hE := printed_budget_at_point (F + 6) (zeroCtx F c)
    (by rw [hlook _ (by decide), hL]) (by rw [hlook _ (by decide), hnA])
    FormalRV.Audit.GidneyEkera2021.Compilation.geRow_defs (fun k ↦ by rw [harr]; exact hsynEq k)
  rw [hL, hM', hA0, hR0, hB0] at h
  have hs : (9916 / 10000 : ℝ) ≤ 1 - FormalRV.Shor.EkeraHastad.Recover.ehTail 1003 1023 (2 ^ 1030)
      (2 ^ 1006) - 1 / 2 ^ 8 - (SExpr.evalF FormalRV.Audit.GidneyEkera2021.Compilation.geRow_defs
        (F + 6) (zeroCtx F c) readBound).re := by
    linarith [noiseless_at_point]
  exact (fx_value _ hs).trans h

#verify_clean rate_block_law
#verify_clean rate_L_law
#verify_clean factory_law
#verify_clean source_at_point
#verify_clean synthesis_at_point
#verify_clean noiseless_at_point
#verify_clean printed_budget_at_point
#verify_clean fx_caps_mem
#verify_clean fx_budget
#verify_clean exp_budget_le
#verify_clean fx_value
#verify_clean success_at_point

end FormalRV.Audit.GidneyEkera2021Fixed.Compilation
