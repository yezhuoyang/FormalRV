import FormalRV.Audit.AliceBob.Semantic.Compilation.PrintedSpec
import FormalRV.Descent.Passes.Noise.LocatedStochastic

/-!
# `AliceBob.qppm` under independent stochastic faults: the printed `success` and `shots` lines

This module follows the artifact theorems of Gidney2025's `Compilation/StochasticSuccess`
(`fault_clauses`, `success_line`, `success_probability_printed`, `success_probability_fault`,
`expected_runs_printed`). The arithmetic of the budget at the paper's rates is in
`Compilation/StochasticSuccess` of this audit (`ab_budget`, `ab_value`, `ab_runs`), and the two
meet at the paper's point in `Validation/PointFault`.

The printed row's outcome is `Pr[ ehGoodPair(…) ∧ c[cb, cb + mx) ≠ 0 ] ≥ 1/8 − E − L`, `E` the
phase-gradient preparation's synthesis budget and `L` the located logical error. Once `L` exceeds
`1/8 − E` the row proves nothing. Under independent stochastic faults
(`FormalRV/Descent/Passes/Noise/LocatedStochastic.lean`: each location of the run, whatever
happened before it, runs as intended with probability at least `1 − q`), every realisation of the
artifact whose locations' budget `Σ q/(1 − q)` is at most `Λ` satisfies

    Pr[ ehGoodPair(…) ∧ c[cb, cb + mx) ≠ 0 ]  ≥  exp(−Λ) · (1/8 − E)

(`success_probability_printed`, `success_probability_fault`). The approximation error `E` is
subtracted and the logical error multiplies. The artifact states these obligations itself, in its
`noise` block (`faults`, `success`, `shots`): `fault_clauses` shows the printed lines are the
row's, `success_probability_printed` proves the `success` line, and `expected_runs_printed` the
`shots` line (`LocatedStochastic.expected_runs_le`). The paper's Assumption 2 and the instance's
numeric margin remain hypotheses, as in `artifact_meets_printed_spec`. The event supplies one
useful sample of the paper's multi-sample recovery; its reciprocal is not a number of factoring
attempts.

The proof composes `artifact_meets_printed_spec` at zero rates for the ideal run (a located
realisation because the artifact passes the located checker: `artifact_checked`,
`locatedGround_ideal`), the row's outcome clause, and `fault_event_ge`.

`success_probability_requests` is the same bound read in the source row's own context and
definition table, with the synthesis error counted by its requests: the instantiated artifact has
`gradBits` of them (`program_requests`), each within `2·10⁻⁹` (`ct_budget_le`), so the bound is
`exp(−Λ) · (1/8 − 2·10⁻⁹·gradBits)`. It reads no synthesis table of the context and no fuel of
the instantiation; it follows Gidney2025's `Compilation/RecoverSuccess.rec_success_fault_in`, for
the row's own event.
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

/-- The row's context with the rates set to zero, the printed counts, and no idle location. -/
noncomputable def zeroCtx (F : Nat) (u : String → Nat) (c : Ctx) : Ctx :=
  withLoc c 0 0 0 (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nL)
    (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nT) ((0 : Nat) : ℂ)

/-- **The printed fault-free obligations are the row's.**  The noise block's `faults` line is the
paper fault model; its `success` line keeps the row's outcome less its logical-error term (`1/8`
less the synthesis budget), multiplied by `exp(−Λ)`; its `shots` line's bound is that same bound. -/
theorem fault_clauses :
    abNoise.faults = some NoiseSurface.paperFaults ∧
      abNoise.success = some (widen gradBound abtrow.outcomes) ∧
      abNoise.shots = some (.sub ((SExpr.lit 1).div (SExpr.lit 8)) gradBound) :=
  ⟨rfl, rfl, rfl⟩

/-- The printed `success` line, unfolded: `Pr[ useful pair ] ≥ exp(−Λ)·(1/8 − E)`. -/
theorem success_line :
    abNoise.success =
      some (.prPred tPred .ge (.sub ((SExpr.lit 1).div (SExpr.lit 8)) gradBound)) := by
  rw [fault_clauses.2.1, abtrow_outcomes, t_outcomes]; rfl

/-- **The printed `success` line of `AliceBob.qppm`, proved.**  Under the hypotheses of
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
    (hreq : SProp'.holds abRow_defs (topFuel F u) c abRow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst abArtifact.gadgets aenv f₀ env abArtifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
      abArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds abRow_defs (topFuel F u) (zeroCtx F u c) (u "dim") abRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ)
    (P : SProp') (b : SExpr) (hP : abNoise.success = some (.prPred P .ge b)) :
    Real.exp (-Λ) * (SExpr.evalF abRow_defs (topFuel F u) (zeroCtx F u c) b).re ≤
      (eventProb abRow_defs (topFuel F u) (zeroCtx F u c) (u "dim") (N ρ) P).re := by
  rw [success_line] at hP
  cases hP
  have hmeet := artifact_meets_printed_spec F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv
    hreq hA2 hmargin hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM
  obtain ⟨⟨actual, hden⟩, hrow⟩ := hmeet.2 f F' sites r hfit hsites hrec
  have hreq' : SProp'.holds gDefs (topFuel F u) c abtrow.requires :=
    (requires_printed (topFuel F u) c).mp hreq
  have hok := artifact_checked F c u aenv env hu hv hreq' D Bmax Rmax ab mb ma hdata hD hA hR hM
    f F' sites r hfit hsites hrec
  -- the ideal run, at zero rates, meets the printed row
  have hrs0 : (⟨0, 0, 0⟩ : LocRates).Nonneg := ⟨le_rfl, le_rfl, le_rfl⟩
  have hrow0 : NoisyRow abRow abRow_defs (topFuel F u) (zeroCtx F u c) (u "dim") D
      (pool ma mb (mb + r)) abRow_traceNormError (c_eval actual) :=
    hrow ⟨0, 0, 0⟩ hrs0 0 (c_eval actual) (locatedGround_ideal hrs0 hden hok).1
  have h2 := (hrow0.2.2 ρ hvρ ha hcl).2
  rw [row_clauses.2.2.2.2, abtrow_outcomes, t_outcomes] at h2
  simp only [widen, widenCmp, outcomesHolds, CmpOp.relR] at h2
  have hL0 : (SExpr.evalF abRow_defs (topFuel F u) (zeroCtx F u c) SpecText.programLterm).re = 0 :=
    lsumE_zero abRow_defs (topFuel F u) c _ _ _
  rw [evalF_sub_any (b := SpecText.programLterm), Complex.sub_re, hL0, sub_zero] at h2
  have hsucc := h2
  -- the event is read on a record window inside the device
  have N0 := ab_top_num _ c u hu hreq'
  have hd := outcomes_on_data (topFuel F u) c u D hu hrb (by have := N0.mx1; omega)
    (by have := N0.g2; omega) (by have := N0.recs; have := N0.recTop; omega)
  obtain ⟨hde, -, -, hfo⟩ := noise_fresh
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nL)
    (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nT) ((0 : Nat) : ℂ)
  have hd0 := (outcomesOnData_congr abRow_defs locNames hde (topFuel F u) (zeroCtx F u c) c
    hagree D _ hfo).mpr hd
  rw [abtrow_outcomes, t_outcomes] at hd0
  have hw0 : (zeroCtx F u c).recBase + eventWidth abRow_defs (topFuel F u) (zeroCtx F u c) tPred
      ≤ D := hd0
  have hwd : (zeroCtx F u c).recBase + eventWidth abRow_defs (topFuel F u) (zeroCtx F u c) tPred
      ≤ u "dim" := by omega
  exact fault_event_ge hden hN hlt Λ hΛ abRow_defs (topFuel F u) (zeroCtx F u c) tPred hwd ρ
    hvρ.1 _ hsucc

/-- **`AliceBob.qppm` under independent stochastic faults.**  Under the hypotheses of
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
    (hreq : SProp'.holds abRow_defs (topFuel F u) c abRow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst abArtifact.gadgets aenv f₀ env abArtifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
      abArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds abRow_defs (topFuel F u) (zeroCtx F u c) (u "dim") abRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) *
        (1 / 8 - (SExpr.evalF abRow_defs (topFuel F u) (zeroCtx F u c) gradBound).re) ≤
      (eventProb abRow_defs (topFuel F u) (zeroCtx F u c) (u "dim") (N ρ) tPred).re := by
  have h := success_probability_printed F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hreq
    hA2 hmargin hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites
    hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl _ _ success_line
  rwa [evalF_sub_any, Complex.sub_re,
    FormalRV.Audit.ShorSucceedsWithBoundedProbability.evalF_one_eighth] at h

/-- **The printed `shots` line of `AliceBob.qppm`, proved.**  If every run, whatever happened
in the runs before it, misses the useful pair with probability at most `1 − exp(−Λ)·b`, `b` the
printed bound (as `success_probability_printed` gives every run of the artifact under faults of
budget `Λ`), the expected number of runs up to the first useful pair is at most
`1 / (exp(−Λ)·b)`. -/
theorem expected_runs_printed (F : Nat) (u : String → Nat) (c : Ctx) (Λ : ℝ) (b : SExpr)
    (_hb : abNoise.shots = some b)
    (hpos : 0 < (SExpr.evalF abRow_defs (topFuel F u) (zeroCtx F u c) b).re) (fail : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤
      1 - Real.exp (-Λ) * (SExpr.evalF abRow_defs (topFuel F u) (zeroCtx F u c) b).re) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤
        1 / (Real.exp (-Λ) * (SExpr.evalF abRow_defs (topFuel F u) (zeroCtx F u c) b).re) :=
  expected_runs_le Λ _ hpos fail h0 hfail

/-- **`AliceBob.qppm` under independent stochastic faults, with the synthesis error counted by
its requests.**  At every parameter point meeting the `requires` of `abtrow`, under the paper's
Assumption 2 and the instance's margin, for a fitted footprint, every realisation `N` of the
artifact with stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the
useful-pair event with probability at least `exp(−Λ) · (1/8 − 2·10⁻⁹·gradBits)`, from every
admitted input. The event is read in the source row's context and definition table. -/
theorem success_probability_requests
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
    (hfit : groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (u "dim") → Square (u "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
      abArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (u "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel F u) c (u "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (u "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 2 / 10 ^ 9 * u "gradBits") ≤
      (eventProb gDefs (topFuel F u) c (u "dim") (N ρ) tPred).re := by
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    (artifact_meets_spec_e2e F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2 hmargin
      D Bmax Rmax ab mb ma hdata hD hA hR hM).2 f F' sites r hfit hsites hrec
  have hε' : ε ≤ 2 / 10 ^ 9 * u "gradBits" := by
    have h := hε.trans (ct_budget_le _ _ _ _ _ _ hinst)
    rwa [program_requests aenv f env u hv hinst] at h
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

#verify_clean fault_clauses
#verify_clean success_line
#verify_clean success_probability_printed
#verify_clean expected_runs_printed
#verify_clean success_probability_fault
#verify_clean success_probability_requests

end FormalRV.Audit.AliceBob.Compilation
