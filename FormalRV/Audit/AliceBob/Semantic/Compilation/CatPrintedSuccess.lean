import FormalRV.Audit.AliceBob.Semantic.Compilation.CatPrintedSpec
import FormalRV.Audit.AliceBob.Semantic.Compilation.PrintedSuccess

/-!
# `AliceBobCat.qppm` under independent stochastic faults: the printed `success` and `shots` lines

This module is `Compilation/PrintedSuccess` for the cat-form stage, from which both chips' encoded
stages are lowered. Under independent stochastic faults (`Descent/Passes/Noise/LocatedStochastic`:
each location of the run, whatever happened before it, runs as intended with probability at least
`1 − q`), every realisation of `AliceBobCat.qppm` whose locations' budget `Σ q/(1 − q)` is at most
`Λ` gives the useful pair with probability at least `exp(−Λ)·(1/8 − E)`, `E` the synthesis budget
of the phase gradient:

* `cat_fault_clauses`, `cat_success_line`: the `noise` block's `faults`, `success` and `shots`
  lines are the row's, as `AliceBob.qppm`'s are;
* `cat_success_probability_printed`, `cat_success_probability_fault`: the printed `success` line,
  read in the printed row's zero-rate context `catZeroCtx`, from `cat_artifact_meets_printed_spec`
  at zero rates and `fault_event_ge`;
* `cat_expected_runs_printed`: the printed `shots` line;
* `cat_success_probability_requests`: the same bound in the source row's context and definition
  table, with the synthesis error counted by the `gradBits` requests (`cat_program_requests`), from
  `cat_artifact_meets_spec_e2e`.

`Validation/CatPointFault` evaluates them at the paper's point with the budgets of
`Compilation/StochasticSuccess` (`cat_budget`, `ldpc_cat_budget`, `ldpc_cat_budget_rounds`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Compilation

open FormalRV.Audit.Gidney2025
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT ct_budget_le)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation (gradBound)
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow abtrow_outcomes abtrow_assumes)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_top_num)

/-- The row's context with the rates set to zero, the cat stage's printed counts, and no idle
location. -/
noncomputable def catZeroCtx (F : Nat) (u : String → Nat) (c : Ctx) : Ctx :=
  withLoc c 0 0 0 (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nL)
    (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nT) ((0 : Nat) : ℂ)

/-- **The printed fault-free obligations of `AliceBobCat.qppm` are the row's**, as those of
`AliceBob.qppm` are (`fault_clauses`). -/
theorem cat_fault_clauses :
    catNoise.faults = some NoiseSurface.paperFaults ∧
      catNoise.success = some (widen gradBound abtrow.outcomes) ∧
      catNoise.shots = some (.sub ((SExpr.lit 1).div (SExpr.lit 8)) gradBound) := by
  obtain ⟨-, -, -, -, hf, hs, hsh⟩ := cat_noise_lines
  rw [hf, hs, hsh]
  exact fault_clauses

/-- The printed `success` line of `AliceBobCat.qppm`, unfolded:
`Pr[ useful pair ] ≥ exp(−Λ)·(1/8 − E)`. -/
theorem cat_success_line :
    catNoise.success =
      some (.prPred tPred .ge (.sub ((SExpr.lit 1).div (SExpr.lit 8)) gradBound)) :=
  cat_noise_lines.2.2.2.2.2.1.trans success_line

/-- **The printed `success` line of `AliceBobCat.qppm`, proved.**  Under the hypotheses of
`cat_artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of the artifact
with stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the event `P` of
the printed line `Pr[ P ]  ≥  exp(-Λ) * (b)` with probability at least `exp(−Λ)·b`, from every
admitted input; `b` is `1/8` less the printed synthesis budget. -/
theorem cat_success_probability_printed
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hreq : SProp'.holds catRow_defs (topFuel F u) c catRow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst catArtifact.gadgets aenv f₀ env catArtifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) catArtifact.gadgets f F' aenv (u "dim") ab mb ma env
      catArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds catRow_defs (topFuel F u) (catZeroCtx F u c) (u "dim")
      catRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ)
    (P : SProp') (b : SExpr) (hP : catNoise.success = some (.prPred P .ge b)) :
    Real.exp (-Λ) * (SExpr.evalF catRow_defs (topFuel F u) (catZeroCtx F u c) b).re ≤
      (eventProb catRow_defs (topFuel F u) (catZeroCtx F u c) (u "dim") (N ρ) P).re := by
  rw [cat_success_line] at hP
  cases hP
  have hmeet := cat_artifact_meets_printed_spec F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A
    hT hv hreq hA2 hmargin hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM
  rw [cat_row_defs] at hreq ha ⊢
  rw [cat_row] at hreq ha
  rw [cat_row_defs, cat_row, cat_row_traceNormError] at hmeet
  obtain ⟨⟨actual, hden⟩, hrow⟩ := hmeet.2 f F' sites r hfit hsites hrec
  have hreq' : SProp'.holds gDefs (topFuel F u) c abtrow.requires :=
    (requires_printed (topFuel F u) c).mp hreq
  have hok := cat_artifact_checked F c u aenv env hu hv hreq' D Bmax Rmax ab mb ma hdata hD hA hR
    hM f F' sites r hfit hsites hrec
  -- the ideal run, at zero rates, meets the printed row
  have hrs0 : (⟨0, 0, 0⟩ : LocRates).Nonneg := ⟨le_rfl, le_rfl, le_rfl⟩
  have hrow0 : NoisyRow abRow abRow_defs (topFuel F u) (catZeroCtx F u c) (u "dim") D
      (pool ma mb (mb + r)) abRow_traceNormError (c_eval actual) :=
    hrow ⟨0, 0, 0⟩ hrs0 0 (c_eval actual) (locatedGround_ideal hrs0 hden hok).1
  have h2 := (hrow0.2.2 ρ hvρ ha hcl).2
  rw [row_clauses.2.2.2.2, abtrow_outcomes, t_outcomes] at h2
  simp only [widen, widenCmp, outcomesHolds, CmpOp.relR] at h2
  have hL0 : (SExpr.evalF abRow_defs (topFuel F u) (catZeroCtx F u c)
      SpecText.programLterm).re = 0 :=
    lsumE_zero abRow_defs (topFuel F u) c _ _ _
  rw [evalF_sub_any (b := SpecText.programLterm), Complex.sub_re, hL0, sub_zero] at h2
  have hsucc := h2
  -- the event is read on a record window inside the device
  have N0 := ab_top_num _ c u hu hreq'
  have hd := outcomes_on_data (topFuel F u) c u D hu hrb (by have := N0.mx1; omega)
    (by have := N0.g2; omega) (by have := N0.recs; have := N0.recTop; omega)
  obtain ⟨hde, -, -, hfo⟩ := noise_fresh
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nL)
    (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nT) ((0 : Nat) : ℂ)
  have hd0 := (outcomesOnData_congr abRow_defs locNames hde (topFuel F u) (catZeroCtx F u c) c
    hagree D _ hfo).mpr hd
  rw [abtrow_outcomes, t_outcomes] at hd0
  have hw0 : (catZeroCtx F u c).recBase +
      eventWidth abRow_defs (topFuel F u) (catZeroCtx F u c) tPred ≤ D := hd0
  have hwd : (catZeroCtx F u c).recBase +
      eventWidth abRow_defs (topFuel F u) (catZeroCtx F u c) tPred ≤ u "dim" := by omega
  exact fault_event_ge hden hN hlt Λ hΛ abRow_defs (topFuel F u) (catZeroCtx F u c) tPred hwd ρ
    hvρ.1 _ hsucc

/-- **`AliceBobCat.qppm` under independent stochastic faults.**  Under the hypotheses of
`cat_artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of the artifact
with stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the useful-pair
event with probability at least `exp(−Λ) · (1/8 − E)`, `E` the printed synthesis budget, from
every admitted input. -/
theorem cat_success_probability_fault
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hreq : SProp'.holds catRow_defs (topFuel F u) c catRow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst catArtifact.gadgets aenv f₀ env catArtifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) catArtifact.gadgets f F' aenv (u "dim") ab mb ma env
      catArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds catRow_defs (topFuel F u) (catZeroCtx F u c) (u "dim")
      catRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) *
        (1 / 8 - (SExpr.evalF catRow_defs (topFuel F u) (catZeroCtx F u c) gradBound).re) ≤
      (eventProb catRow_defs (topFuel F u) (catZeroCtx F u c) (u "dim") (N ρ) tPred).re := by
  have h := cat_success_probability_printed F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv
    hreq hA2 hmargin hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit
    hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl _ _ cat_success_line
  rwa [evalF_sub_any, Complex.sub_re,
    FormalRV.Audit.ShorSucceedsWithBoundedProbability.evalF_one_eighth] at h

/-- **The printed `shots` line of `AliceBobCat.qppm`, proved.**  If every run, whatever happened in
the runs before it, misses the useful pair with probability at most `1 − exp(−Λ)·b`, `b` the
printed bound (as `cat_success_probability_printed` gives every run of the artifact under faults of
budget `Λ`), the expected number of runs up to the first useful pair is at most
`1 / (exp(−Λ)·b)`. -/
theorem cat_expected_runs_printed (F : Nat) (u : String → Nat) (c : Ctx) (Λ : ℝ) (b : SExpr)
    (_hb : catNoise.shots = some b)
    (hpos : 0 < (SExpr.evalF catRow_defs (topFuel F u) (catZeroCtx F u c) b).re) (fail : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤
      1 - Real.exp (-Λ) * (SExpr.evalF catRow_defs (topFuel F u) (catZeroCtx F u c) b).re) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤
        1 / (Real.exp (-Λ) * (SExpr.evalF catRow_defs (topFuel F u) (catZeroCtx F u c) b).re) :=
  expected_runs_le Λ _ hpos fail h0 hfail

/-- **`AliceBobCat.qppm` under independent stochastic faults, with the synthesis error counted by
its requests.**  At every parameter point meeting the `requires` of `abtrow`, under the paper's
Assumption 2 and the instance's margin, for a fitted footprint, every realisation `N` of the cat
artifact with stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the
useful-pair event with probability at least `exp(−Λ) · (1/8 − 2·10⁻⁹·gradBits)`, from every
admitted input. The event is read in the source row's context and definition table. -/
theorem cat_success_probability_requests
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) catArtifact.gadgets f F' aenv (u "dim") ab mb ma env
      catArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel F u) c (u "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 2 / 10 ^ 9 * u "gradBits") ≤
      (eventProb gDefs (topFuel F u) c (u "dim") (N ρ) tPred).re := by
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    (cat_artifact_meets_spec_e2e F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2
      hmargin D Bmax Rmax ab mb ma hdata hD hA hR hM).2 f F' sites r hfit hsites hrec
  have hε' : ε ≤ 2 / 10 ^ 9 * u "gradBits" := by
    have h := hε.trans (ct_budget_le _ _ _ _ _ _ hinst)
    rwa [cat_program_requests aenv f env u hv hinst] at h
  -- the event is read on a record window inside the data region
  have N0 := ab_top_num _ c u hu hr
  have hd : OutcomesOnData gDefs (topFuel F u) c D abtrow.outcomes := by
    rw [abtrow_outcomes]
    exact Gidney2025.Compilation.outcomes_on_data (topFuel F u) c u D hu hrb
      (by have := N0.mx1; omega) (by have := N0.g2; omega)
      (by have := N0.recs; have := N0.recTop; omega)
  have hw := happ.outcomes (by omega) hd ρ hvρ ha hcl
  rw [abtrow_outcomes, t_outcomes] at hw hd
  obtain ⟨p, hp, hpe⟩ := hw
  simp only [CmpOp.relR,
    FormalRV.Audit.ShorSucceedsWithBoundedProbability.evalF_one_eighth] at hp
  have hs : 1 / 8 - 2 / 10 ^ 9 * u "gradBits" ≤
      (eventProb gDefs (topFuel F u) c (u "dim") (c_eval actual ρ) tPred).re := by
    have := (abs_le.mp hpe).1
    linarith
  have hwd : c.recBase + eventWidth gDefs (topFuel F u) c tPred ≤ u "dim" := by
    have : c.recBase + eventWidth gDefs (topFuel F u) c tPred ≤ D := hd
    omega
  exact fault_event_ge hden hN hlt Λ hΛ gDefs (topFuel F u) c tPred hwd ρ hvρ.1 _ hs

#verify_clean cat_fault_clauses
#verify_clean cat_success_line
#verify_clean cat_success_probability_printed
#verify_clean cat_success_probability_fault
#verify_clean cat_expected_runs_printed
#verify_clean cat_success_probability_requests

end FormalRV.Audit.AliceBob.Compilation
