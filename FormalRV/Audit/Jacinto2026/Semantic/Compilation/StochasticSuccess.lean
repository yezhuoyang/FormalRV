import FormalRV.Audit.Jacinto2026.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.Jacinto2026.Semantic.Validation.PaperPointRequires
import FormalRV.Audit.Jacinto2026.Resource.Logical.PaperModel
import FormalRV.Descent.Passes.Noise.LocatedStochastic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `Jacinto2026.qppm` under independent stochastic faults, and the bound at the monolithic point

`PrintedSpec.success_probability_value` subtracts the located logical error from the noiseless
bound.  Under independent stochastic faults (`Descent/Passes/LocatedStochastic.lean`: each location
of the run, whatever happened before it, runs as intended with probability at least `1 − q`),
every realisation of the artifact whose locations' budget `Σ q/(1 − q)` is at most `Λ` satisfies

    Pr[ ehRecoverable(…) ]  ≥  exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)

(`success_probability_printed`, `success_probability_fault`): the approximation error `E`, the
printed synthesis budget of the readout, is subtracted, and the logical error multiplies.  The
artifact states these obligations in its `noise` block (`faults`, `success`, `shots`);
`fault_clauses` shows the printed lines are the row's.  Nothing about the source is assumed: the
row is proved from its premises (`PrintedSpec.artifact_meets_printed_spec`).

## The numbers at the monolithic point

* `bound_at_point` (`Semantic/Validation`): at Ekerå–Håstad's `ℓ = 1003`, `m = 1023`,
  `A = 2^1030`, `r₀ = 2^1006` and `ehB = 3`, the largest the runway guard admits at `c_pad = 28`,
  `1 − ehTail − 2^{−3} ≥ 0.87`;
* `printed_budget_at_point`: with the context's `synthEps` table the certified per-depth error
  (`ctDepthEps`), the printed `E` is at most `10^{−4}` (`3029` bits, each at most
  `29·10⁻⁹ + 2⁻²⁸`);
* `jc_budget`, `jc_value`: the locations of the listing of record `Jacinto2026.sysprog` at the
  monolithic point (VM verdict `RESOURCE_VALIDATED`, 3,214,528,353,010,346 ns = 37.2 days,
  `Resource/Reports/PaperPoint/vm.json`), at the paper's rates, give `Λ ≤ 0.5604`, and then the
  run recovers with probability at least `0.4966`.

The location counts and the rates are stated inputs, not proved here:
* `26,627,030,431,349,401` rounds of the maintained `d = 35` blocks (`1,000 ns` rounds) and the
  other allocated qubit-time, `48,990,059,366,041,067,359` qubit-ns, in `39,991,885,196,769` chunks
  of one block-round (`1,225` qubits), at the paper's Eq. (1),
  `x = 2α(p/p_th)^((d+1)/2) = (1/10)·(100/743)^18 ≈ 2.1·10⁻¹⁷` (`α = 0.05`, `p = 10⁻³`,
  `p_th = 7.43·10⁻³`; `PaperModel.idle 35`, `jcRateBlock_eq`);
* `1,604,348,336` CCZ states and `30,297,360` `|T>` states at the output error of the paper's
  factory 4, `2.1·10⁻¹³` (`tab: factories`); the `|T>` states of the readout's rotations, which the
  paper does not cost, are charged as CCZ states;
* `3,275,335,325` `|Y+>` preparations at one logical measurement's `d = 35` rounds, `35·x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.Jacinto2026.Semantic (jcDefs jcTop)
open FormalRV.Audit.Jacinto2026.Driver (JcReq jc_req_of_requires jacinto_resource_definitions)
open FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent (recBound recBound_value)
open FormalRV.Audit.ReadBaseEvent (eventRec)

/-- The row's context with the rates set to zero, the printed counts, and no idle location. -/
noncomputable def zeroCtx (F : Nat) (c : Ctx) : Ctx :=
  withLoc c 0 0 0 (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nL)
    (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nT) ((0 : Nat) : ℂ)

/-- ★ **The printed fault-free obligations are the row's.**  The noise block's `faults` line is the
paper fault model; its `success` line keeps the row's outcome less its logical-error term (the
source bound less the synthesis budget), multiplied by `exp(−Λ)`; its `shots` line's bound is that
same bound. -/
theorem fault_clauses :
    jcNoise.faults = some NoiseSurface.paperFaults ∧
      jcNoise.success = some (widen splitBound jcTop.outcomes) ∧
      jcNoise.shots = some (.sub recBound splitBound) :=
  ⟨rfl, rfl, rfl⟩

/-- The printed `success` line, unfolded: `Pr[ ehRecoverable(…) ] ≥ exp(−Λ)·(recBound − E)`. -/
theorem success_line :
    jcNoise.success = some (.prPred eventRec .ge (.sub recBound splitBound)) := by
  rw [fault_clauses.2.1, source_outcomes]; rfl

/-- ★★★★★★★ **The printed `success` line of `Jacinto2026.qppm`.**  Under the hypotheses of
`artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of the artifact with
stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the event `P` of the
printed line `Pr[ P ]  ≥  exp(-Λ) * (b)` with probability at least `exp(−Λ)·b`, from every
admitted input; `b` is the source bound less the printed synthesis budget. -/
theorem success_probability_printed
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcRow_defs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcRow_defs (F + 6) c jcRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst jcArtifact.gadgets aenv f₀ env jcArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      jcArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds jcRow_defs (F + 6) (zeroCtx F c) (v "dim") jcRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (P : SProp') (b : SExpr) (hP : jcNoise.success = some (.prPred P .ge b)) :
    Real.exp (-Λ) * (SExpr.evalF jcRow_defs (F + 6) (zeroCtx F c) b).re ≤
      (eventProb jcRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) P).re := by
  rw [success_line] at hP
  cases hP
  have hmeet := artifact_meets_printed_spec F env venv aenv c v T KC KCbar hv hargs hrecord hT hTT
    hKC hKCb hKCT hKCbT hreq hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM
  obtain ⟨⟨actual, hden⟩, hrow⟩ := hmeet.2 f F' sites r hfit hsites hrec
  have hreq' := hreq
  rw [row_clauses.1, row_defs] at hreq'
  have hok := artifact_checked F env aenv c v T hv hargs hT hreq' D Bmax Rmax ab mb ma hdata hD hA
    hR hM f F' sites r hfit hsites hrec
  -- the ideal run, at zero rates, meets the printed row
  have hrs0 : (⟨0, 0, 0⟩ : LocRates).Nonneg := ⟨le_rfl, le_rfl, le_rfl⟩
  have hrow0 : LocatedRow jcRow jcRow_defs (F + 6) (zeroCtx F c) (v "dim") D
      (pool ma mb (mb + r)) jcRow_traceNormError (c_eval actual) :=
    hrow ⟨0, 0, 0⟩ hrs0 0 (c_eval actual) (locatedGround_ideal hrs0 hden hok).1
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nL)
    (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nT) ((0 : Nat) : ℂ)
  have hsucc := success_probability hrow0 ρ hvρ ha hcl
  have hL0 : (SExpr.evalF jcRow_defs (F + 6) (zeroCtx F c) lsumE).re = 0 :=
    lsumE_zero jcRow_defs (F + 6) c _ _ _
  rw [hL0, sub_zero] at hsucc
  rw [evalF_sub_any, Complex.sub_re]
  -- the event is read on a record window inside the device
  have hbase := record_base F c v hv (record_of_row F c hrecord)
  have Rq := jc_req_of_requires F c v T hv hT hreq'
  have hd := outcomes_on_data F c v T D hv hbase Rq hdata
  obtain ⟨hde, -, -, hfo⟩ := noise_fresh
  have hd0 := (outcomesOnData_congr jcRow_defs locNames hde (F + 6) (zeroCtx F c) c hagree D _
    hfo).mpr hd
  rw [source_outcomes] at hd0
  have hw0 : (zeroCtx F c).recBase +
      eventWidth jcRow_defs (F + 6) (zeroCtx F c) eventRec ≤ D := hd0
  have hwd : (zeroCtx F c).recBase +
      eventWidth jcRow_defs (F + 6) (zeroCtx F c) eventRec ≤ v "dim" := by
    omega
  exact fault_event_ge hden hN hlt Λ hΛ jcRow_defs (F + 6) (zeroCtx F c) eventRec hwd ρ hvρ.1 _
    hsucc

/-- ★★★★★★★ **`Jacinto2026.qppm` under independent stochastic faults, evaluated.**  The printed
`success` line with its source bound read: the run recovers with probability at least
`exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)`, `E` the printed synthesis budget. -/
theorem success_probability_fault
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcRow_defs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcRow_defs (F + 6) c jcRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst jcArtifact.gadgets aenv f₀ env jcArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      jcArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds jcRow_defs (F + 6) (zeroCtx F c) (v "dim") jcRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (h5 : 5 ≤ v "ehL" + v "ehM") :
    Real.exp (-Λ) *
        (1 - FormalRV.Shor.EkeraHastad.Recover.ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") -
          1 / 2 ^ v "ehB" - (SExpr.evalF jcRow_defs (F + 6) (zeroCtx F c) splitBound).re) ≤
      (eventProb jcRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) eventRec).re := by
  have h := success_probability_printed F env venv aenv c v T KC KCbar hv hargs hrecord hT hTT hKC
    hKCb hKCT hKCbT hreq hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r
    hfit hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl _ _ success_line
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nL)
    (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nT) ((0 : Nat) : ℂ)
  have hlook : ∀ s, s ∉ locNames → (zeroCtx F c).lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  rw [evalF_sub_any, Complex.sub_re] at h
  rw [row_defs, jacinto_resource_definitions] at h ⊢
  rwa [recBound_value (F + 5) (zeroCtx F c) (v "ehM") (v "ehL") (v "ehA")
    (v "ehR0") (v "ehB") h5 (hlook _ (by decide)) (hlook _ (by decide)) (hlook _ (by decide))
    (hlook _ (by decide)) (hlook _ (by decide))] at h

/-- ★★ **The printed `shots` line of `Jacinto2026.qppm`.**  If every run, whatever happened in the
runs before it, fails with probability at most `1 − exp(−Λ)·b`, `b` the printed bound, the
expected number of runs up to the first that recovers is at most `1 / (exp(−Λ)·b)`. -/
theorem expected_runs_printed (F : Nat) (c : Ctx) (Λ : ℝ) (b : SExpr)
    (_hb : jcNoise.shots = some b)
    (hpos : 0 < (SExpr.evalF jcRow_defs (F + 6) (zeroCtx F c) b).re) (fail : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤
      1 - Real.exp (-Λ) * (SExpr.evalF jcRow_defs (F + 6) (zeroCtx F c) b).re) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤
        1 / (Real.exp (-Λ) * (SExpr.evalF jcRow_defs (F + 6) (zeroCtx F c) b).re) :=
  expected_runs_le Λ _ hpos fail h0 hfail

/-! ## The numbers at the monolithic point -/

/-- ★★ **The printed synthesis budget at the monolithic point is at most `10^{−4}`**, with the
context's `synthEps` table the certified per-depth error. -/
theorem printed_budget_at_point (fuel : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, name ∉ locNames → c.lookupVar name = (v name : ℂ)) (Rq : JcReq v T)
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k) :
    (SExpr.evalF jcRow_defs fuel c splitBound).re ≤ 1 / 10 ^ 4 := by
  obtain ⟨h1, h2⟩ := windows_fit v T Rq
  rw [splitBound_value jcRow_defs fuel c (v "numFullExp") (v "wExp") (v "ehL") (v "nA")
    (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide))
    (by rw [Rq.nA, Rq.ehL, Rq.ehM]; norm_num) h1]
  rw [show (fun k ↦ (c.lookupArr "synthEps" k).re) = ctDepthEps from funext hsynEq,
    splitWeight_eq _ _ _ _ _ h1 h2]
  refine (recycledWeight_le ctDepthEps _ (by positivity) ctDepthEps_prefix_le _ _ _ _).trans ?_
  rw [Rq.ehL, Rq.nA, Rq.ehL, Rq.ehM]
  norm_num

/-- The paper's per-round logical error of a `d = 35` block, Eq. (1):
`2α(p/p_th)^((d+1)/2)` at `α = 0.05`, `p = 10⁻³`, `p_th = 7.43·10⁻³`. -/
noncomputable def jcRateBlock : ℝ := 1 / 10 * (100 / 743) ^ 18

/-- …the paper model's idle term at `d = 35` (`Resource/Logical/PaperModel.idle`). -/
theorem jcRateBlock_eq :
    jcRateBlock = (FormalRV.Audit.Jacinto2026.PaperModel.idle 35 : ℝ) := by
  simp [jcRateBlock, FormalRV.Audit.Jacinto2026.PaperModel.idle,
    FormalRV.Audit.Jacinto2026.PaperModel.ratio]

/-- The output error of the paper's factory 4, `2.1·10⁻¹³` (`tab: factories`), charged to every
CCZ and `|T>` state. -/
noncomputable def jcRateMagic : ℝ := 21 / 10 ^ 14

/-- One logical measurement's `d = 35` rounds, charged to every `|Y+>` preparation. -/
noncomputable def jcRateY : ℝ := 35 * jcRateBlock

/-- The rate caps of the recorded run's locations. -/
noncomputable def jcCaps : List ℝ :=
  List.replicate (26627030431349401 + 39991885196769) jcRateBlock ++
    List.replicate (1604348336 + 30297360) jcRateMagic ++
    List.replicate 3275335325 jcRateY

theorem jc_caps_mem : ∀ c ∈ jcCaps, 0 ≤ c ∧ c < 1 := by
  intro c hc
  simp only [jcCaps, List.mem_append, List.mem_replicate] at hc
  rcases hc with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · unfold jcRateBlock; norm_num
  · unfold jcRateMagic; norm_num
  · unfold jcRateY jcRateBlock; norm_num

/-- ★ **The budget of the recorded run's locations** is at most `0.5604`. -/
theorem jc_budget : (jcCaps.map (fun q ↦ q / (1 - q))).sum ≤ 5604 / 10000 := by
  rw [jcCaps, List.map_append, List.map_append, List.sum_append, List.sum_append,
    budget_replicate, budget_replicate, budget_replicate]
  unfold jcRateY jcRateBlock jcRateMagic
  norm_num

/-- `exp(0.5604) ≤ 1.7514`. -/
theorem exp_5604_le : Real.exp (5604 / 10000) ≤ 17514 / 10000 := by
  have hb := Real.exp_bound (x := 5604 / 10000) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (n := 10) (by norm_num)
  have hb2 := (abs_le.mp hb).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb2
  linarith

/-- ★★ **The bound at the paper's rates**: `exp(−0.5604) · s ≥ 0.4966` for a noiseless bound
`s ≥ 0.8699`. -/
theorem jc_value (s : ℝ) (hs : 8699 / 10000 ≤ s) :
    (4966 : ℝ) / 10 ^ 4 ≤ Real.exp (-(5604 / 10000)) * s := by
  have hpos : 0 < Real.exp (5604 / 10000) := Real.exp_pos _
  have hK : (4966 : ℝ) / 10 ^ 4 ≤ 8699 / 10000 * (Real.exp (5604 / 10000))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc (4966 : ℝ) / 10 ^ 4 * Real.exp (5604 / 10000)
        ≤ 4966 / 10 ^ 4 * (17514 / 10000) := mul_le_mul_of_nonneg_left exp_5604_le (by norm_num)
      _ ≤ 8699 / 10000 := by norm_num
  rw [Real.exp_neg]
  calc (4966 : ℝ) / 10 ^ 4 ≤ 8699 / 10000 * (Real.exp (5604 / 10000))⁻¹ := hK
    _ ≤ (Real.exp (5604 / 10000))⁻¹ * s := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpos.le)

/-- ★★★★★★★ **The success probability at the monolithic point.**  At the paper point of
`jacinto2026` (`ℓ = 1003`, `m = 1023`, `A = 2^1030`, `r₀ = 2^1006`, `ehB = 3`), with the context's
`synthEps` table the certified per-depth error, every realisation of the artifact whose
locations' fault budget is at most `0.5604` (the listing of record at the paper's rates,
`jc_budget`) recovers the period's lattice pair with probability at least `0.4966` per run. -/
theorem success_at_point
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcRow_defs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcRow_defs (F + 6) c jcRow.requires)
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst jcArtifact.gadgets aenv f₀ env jcArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (hA0 : v "ehA" = 2 ^ 1030) (hR0 : v "ehR0" = 2 ^ 1006) (hB0 : v "ehB" = 3)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      jcArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 5604 / 10000)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds jcRow_defs (F + 6) (zeroCtx F c) (v "dim") jcRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ) :
    (4966 : ℝ) / 10 ^ 4 ≤
      (eventProb jcRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) eventRec).re := by
  have hreq' := hreq
  rw [row_clauses.1, row_defs] at hreq'
  have Rq := jc_req_of_requires F c v T hv hT hreq'
  have h5 : 5 ≤ v "ehL" + v "ehM" := by rw [Rq.ehL, Rq.ehM]; norm_num
  have hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re := fun k ↦ (hsynEq k).ge
  have h := success_probability_fault F env venv aenv c v T KC KCbar hv hargs hrecord hT hTT hKC
    hKCb hKCT hKCbT hreq hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r
    hfit hsites hrec N qs hN hlt _ hΛ ρ hvρ ha hcl h5
  -- the noiseless part at the point
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nL)
    (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nT) ((0 : Nat) : ℂ)
  have hlook : ∀ s, s ∉ locNames → (zeroCtx F c).lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  have harr : ∀ k, (zeroCtx F c).lookupArr "synthEps" k = c.lookupArr "synthEps" k := by
    intro k
    simp only [Ctx.lookupArr, zeroCtx, hagree.arrs]
  have hE := printed_budget_at_point (F + 6) (zeroCtx F c) v T hlook Rq
    (fun k ↦ by rw [harr]; exact hsynEq k)
  rw [Rq.ehL, Rq.ehM, hA0, hR0, hB0] at h
  have hs : (8699 / 10000 : ℝ) ≤ 1 - FormalRV.Shor.EkeraHastad.Recover.ehTail 1003 1023 (2 ^ 1030)
      (2 ^ 1006) - 1 / 2 ^ 3 - (SExpr.evalF jcRow_defs (F + 6) (zeroCtx F c) splitBound).re := by
    linarith [FormalRV.Audit.Jacinto2026.PaperPointRequires.bound_at_point]
  exact (jc_value _ hs).trans h

#verify_clean fault_clauses
#verify_clean success_probability_printed
#verify_clean success_probability_fault
#verify_clean expected_runs_printed
#verify_clean printed_budget_at_point
#verify_clean jcRateBlock_eq
#verify_clean jc_caps_mem
#verify_clean jc_budget
#verify_clean exp_5604_le
#verify_clean jc_value
#verify_clean success_at_point

end FormalRV.Audit.Jacinto2026.Compilation
