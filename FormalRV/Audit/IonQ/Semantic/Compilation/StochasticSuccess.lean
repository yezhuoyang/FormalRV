import FormalRV.Audit.IonQ.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.IonQ.Resource.Logical.SuccessModel
import FormalRV.Descent.Passes.Noise.StochasticValue

/-!
# `IonQ.qppm` under independent stochastic faults, and the number of runs

`PrintedSpec.success_probability` subtracts the located logical error from the noiseless bound.
Under independent stochastic faults (`FormalRV/Descent/Passes/Noise/LocatedStochastic.lean`: each
location of the run, whatever happened before it, runs as intended with probability at least
`1 − q`), every realisation of the artifact whose locations' budget `Σ q/(1 − q)` is at most `Λ`
satisfies, under the run's masks,

    Pr[ iqGood(…) ]  ≥  exp(−Λ) · (pGoodNum/pGoodDen − E)

(`success_probability_printed`, `success_probability_fault`): the approximation error `E`, the
printed synthesis budget of the readout, is subtracted, and the logical error multiplies.  The
artifact states these obligations in its `noise` block (`faults`, `success`, `shots`);
`fault_clauses` shows the printed lines are the row's.

## The mean over the masks, and the runs

The row's bound `pGoodNum/pGoodDen` is the run's own probability of a good pair before errors.
`mean_success` takes the mean over the masks: with the bound of each run within `1/D` of its
probability from below, and the mean of the probabilities at least `B`
(`Row.iq_top_success_prob`), the mean probability that the artifact's records hold a good pair is
at least `exp(−Λ)·(B − 1/D − E)`.

## The numbers at the paper's point

* `printed_budget_le`: with the context's `synthEps` table the certified per-depth error, the
  printed `E` is at most `(w0 + nWin·wWin)·(29·10⁻⁹ + 2⁻²⁸)`: at the paper's `466` bits, at most
  `2·10⁻⁵` (`printed_budget_at_point`).
* `iq_value`: `exp(−0.30731)·s ≥ 0.4066` for `s ≥ 0.55297`; `mean_at_point`: with `B = 0.553`
  (`Success.paper_oracle_success`'s figure), `D = 10⁶`, `E ≤ 2·10⁻⁵` and `Λ ≤ 0.30731`, the mean is
  at least `0.4066`, so at most `2.46` runs are expected (`runs_at_point`).

`Λ ≤ 0.30731` is the paper's own count of logical operations at its own rates
(`Resource/Logical/SuccessModel`): no listing of this program on the paper's architecture exists,
so, unlike the other audits, the locations are not those of a validated run.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqDefs iqTop)
open FormalRV.Audit.IonQ.Driver (IqWindows WinOK iqGoodProb IqReq iq_req_of_requires iqQ iqR0 iqRb
  iqNE iqNA iqEvent iqBound source_outcomes bound_value)

/-- The row's context with the rates set to zero, the printed counts, and no idle location. -/
noncomputable def zeroCtx (F : Nat) (c : Ctx) : Ctx :=
  withLoc c 0 0 0 (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nL)
    (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nT) ((0 : Nat) : ℂ)

/-- **The printed fault-free obligations are the row's.**  The noise block's `faults` line is the
paper fault model; its `success` line keeps the row's outcome less its logical-error term (the
source bound less the synthesis budget), multiplied by `exp(−Λ)`; its `shots` line's bound is that
same bound. -/
theorem fault_clauses :
    iqNoise.faults = some NoiseSurface.paperFaults ∧
      iqNoise.success = some (widen headBound iqTop.outcomes) ∧
      iqNoise.shots = some (.sub iqBound headBound) :=
  ⟨rfl, rfl, rfl⟩

/-- The printed `success` line, unfolded: `Pr[ iqGood(…) ] ≥ exp(−Λ)·(pGoodNum/pGoodDen − E)`. -/
theorem success_line :
    iqNoise.success = some (.prPred iqEvent .ge (.sub iqBound headBound)) := by
  rw [fault_clauses.2.1, source_outcomes]; rfl

/-- **The printed `success` line of `IonQ.qppm`.**  Under the hypotheses of
`artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of the artifact with
stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the event `P` of the
printed line `Pr[ P ]  ≥  exp(-Λ) * (b)` with probability at least `exp(−Λ)·b`, from every
admitted input; `b` is the row's bound less the printed synthesis budget. -/
theorem success_probability_printed
    (F f0 : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, iqRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqRow_defs (F + 6) c width))
    (harr : ∀ nm, countA.contains nm = true → ∀ r,
      c.lookupArr nm r = (FormalRV.Symbolic.tableOf aenv nm r : ℂ))
    (hreq : SProp'.holds iqRow_defs (F + 6) c iqRow.requires)
    (hcon : IqWindows (v "dim") aenv v f0 (fun _ M ↦ WinOK v M))
    (hgood : ∀ Cs : BaseCom (v "dim"),
      GAt iqInlinedGadgets aenv (v "dim") env 0 iqInlinedProgram Cs →
      (v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) ≤ iqGoodProb v Cs)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst iqArtifact.gadgets aenv f₀ env iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v + iqNE v ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) iqArtifact.gadgets f F' aenv ab mb ma env
      iqArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) iqArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      iqArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F c) (v "dim") iqRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (P : SProp') (b : SExpr) (hP : iqNoise.success = some (.prPred P .ge b)) :
    Real.exp (-Λ) * (SExpr.evalF iqRow_defs (F + 6) (zeroCtx F c) b).re ≤
      (eventProb iqRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) P).re := by
  rw [success_line] at hP
  cases hP
  have hmeet := artifact_meets_printed_spec F f0 env venv aenv c v hv hargs hrecord harr hreq hcon
    hgood hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM
  obtain ⟨⟨actual, hden⟩, hrow⟩ := hmeet.2 f F' sites r hfit hsites hrec
  have hreq' := hreq
  rw [row_clauses.1, row_defs] at hreq'
  have hadm := Admission.main_admitCall_of_requires D aenv (F + 6) c v hv hreq' env hargs hdata
  have hok := artifact_checked env aenv (v "dim") D Bmax Rmax ab mb ma _ hadm hD hA hR hM f F'
    sites r hfit hsites hrec
  -- the ideal run, at zero rates, meets the printed row
  have hrs0 : (⟨0, 0, 0⟩ : LocRates).Nonneg := ⟨le_rfl, le_rfl, le_rfl⟩
  have hrow0 : NoisyRow iqRow iqRow_defs (F + 6) (zeroCtx F c) (v "dim") D
      (pool ma mb (mb + r)) iqRow_traceNormError (c_eval actual) :=
    hrow ⟨0, 0, 0⟩ hrs0 0 (c_eval actual) (locatedGround_ideal hrs0 hden hok).1
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nL)
    (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nT) ((0 : Nat) : ℂ)
  have hsucc := success_probability hrow0 ρ hvρ ha hcl
  have hL0 : (SExpr.evalF iqRow_defs (F + 6) (zeroCtx F c) SpecText.programLterm).re = 0 :=
    lsumE_zero iqRow_defs (F + 6) c _ _ _
  rw [hL0, sub_zero] at hsucc
  rw [evalF_sub_any, Complex.sub_re]
  -- the event is read on a record window inside the device
  have hrecord' := record_of_row F c v hv hrecord
  have hbase := FormalRV.Audit.IonQ.Driver.record_base (F + 6) c v hv hrecord'
  have Rq := iq_req_of_requires (F + 6) c v hv hreq'
  have hd := outcomes_on_data F c v D hv hbase Rq hdata
  obtain ⟨hde, -, -, hfo⟩ := noise_fresh
  have hd0 := (outcomesOnData_congr iqRow_defs locNames hde (F + 6) (zeroCtx F c) c hagree D _
    hfo).mpr hd
  rw [source_outcomes] at hd0
  have hw0 : (zeroCtx F c).recBase +
      eventWidth iqRow_defs (F + 6) (zeroCtx F c) iqEvent ≤ D := hd0
  have hwd : (zeroCtx F c).recBase +
      eventWidth iqRow_defs (F + 6) (zeroCtx F c) iqEvent ≤ v "dim" := by
    omega
  exact fault_event_ge hden hN hlt Λ hΛ iqRow_defs (F + 6) (zeroCtx F c) iqEvent hwd ρ hvρ.1 _
    hsucc

/-- **`IonQ.qppm` under independent stochastic faults, evaluated.**  The printed `success` line
with its bound read: under the run's masks the records hold a good pair with probability at least
`exp(−Λ) · (pGoodNum/pGoodDen − E)`, `E` the printed synthesis budget. -/
theorem success_probability_fault
    (F f0 : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, iqRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqRow_defs (F + 6) c width))
    (harr : ∀ nm, countA.contains nm = true → ∀ r,
      c.lookupArr nm r = (FormalRV.Symbolic.tableOf aenv nm r : ℂ))
    (hreq : SProp'.holds iqRow_defs (F + 6) c iqRow.requires)
    (hcon : IqWindows (v "dim") aenv v f0 (fun _ M ↦ WinOK v M))
    (hgood : ∀ Cs : BaseCom (v "dim"),
      GAt iqInlinedGadgets aenv (v "dim") env 0 iqInlinedProgram Cs →
      (v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) ≤ iqGoodProb v Cs)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst iqArtifact.gadgets aenv f₀ env iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v + iqNE v ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) iqArtifact.gadgets f F' aenv ab mb ma env
      iqArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) iqArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      iqArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F c) (v "dim") iqRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * ((v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) -
        (SExpr.evalF iqRow_defs (F + 6) (zeroCtx F c) headBound).re) ≤
      (eventProb iqRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) iqEvent).re := by
  have h := success_probability_printed F f0 env venv aenv c v hv hargs hrecord harr hreq hcon
    hgood hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit
    hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl _ _ success_line
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nL)
    (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nT) ((0 : Nat) : ℂ)
  have hlook : ∀ s, s ∉ locNames → (zeroCtx F c).lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  rw [evalF_sub_any, Complex.sub_re] at h
  have hb : (SExpr.evalF iqRow_defs (F + 6) (zeroCtx F c) iqBound).re =
      (v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) := by
    unfold iqBound
    rw [evalF_div_any, evalF_var_any, evalF_var_any, hlook _ (by decide), hlook _ (by decide)]
    rw [show ((v "pGoodNum" : ℕ) : ℂ) / ((v "pGoodDen" : ℕ) : ℂ) =
      (((v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rwa [hb] at h

/-- **The printed `shots` line of `IonQ.qppm`.**  If every run, whatever happened in the runs
before it, fails with probability at most `1 − exp(−Λ)·b`, `b` the printed bound, the expected
number of runs up to the first that reads a good pair is at most `1 / (exp(−Λ)·b)`. -/
theorem expected_runs_printed (F : Nat) (c : Ctx) (Λ : ℝ) (b : SExpr)
    (_hb : iqNoise.shots = some b)
    (hpos : 0 < (SExpr.evalF iqRow_defs (F + 6) (zeroCtx F c) b).re) (fail : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤
      1 - Real.exp (-Λ) * (SExpr.evalF iqRow_defs (F + 6) (zeroCtx F c) b).re) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤
        1 / (Real.exp (-Λ) * (SExpr.evalF iqRow_defs (F + 6) (zeroCtx F c) b).re) :=
  expected_runs_le Λ _ hpos fail h0 hfail

/-! ## The mean over the masks -/

/-- **The mean over the masks of the artifact's success.**  For each choice `ω` of the masks, let
`g ω` be the probability of a good pair before errors and `P ω` the probability that the
artifact's records hold one.  If each run's row carries as its bound `num ω / D`, within `1/D` of
`g ω` from below (`D·g ω < num ω + 1`), so that `exp(−Λ)·(num ω/D − E) ≤ P ω`
(`success_probability_fault`), and the mean of `g` is at least `B`
(`Row.iq_top_success_prob`), the mean of `P` is at least `exp(−Λ)·(B − 1/D − E)`. -/
theorem mean_success {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (Λ E B : ℝ) (D : ℕ) (hD : 0 < D) (g P : Ω → ℝ) (num : Ω → ℕ)
    (hnum : ∀ ω, (D : ℝ) * g ω < num ω + 1)
    (hrun : ∀ ω, Real.exp (-Λ) * ((num ω : ℝ) / D - E) ≤ P ω)
    (hB : B ≤ ∑ ω, w ω * g ω) :
    Real.exp (-Λ) * (B - 1 / D - E) ≤ ∑ ω, w ω * P ω := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hfl : ∀ ω, g ω - 1 / D ≤ (num ω : ℝ) / D := by
    intro ω
    have h1 := hnum ω
    rw [le_div_iff₀ hDr]
    have : (g ω - 1 / D) * D = D * g ω - 1 := by field_simp
    rw [this]
    linarith
  have hexp : 0 ≤ Real.exp (-Λ) := (Real.exp_pos _).le
  calc Real.exp (-Λ) * (B - 1 / D - E)
      ≤ Real.exp (-Λ) * (∑ ω, w ω * g ω - 1 / D - E) :=
        mul_le_mul_of_nonneg_left (by linarith) hexp
    _ = ∑ ω, w ω * (Real.exp (-Λ) * (g ω - 1 / D - E)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        rw [Finset.mul_sum]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        ring
    _ ≤ ∑ ω, w ω * P ω :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (by linarith [hfl ω]) hexp).trans (hrun ω)) (hw0 ω)

/-! ## The numbers at the paper's point -/

/-- **The printed synthesis budget is at most `(w0 + nWin·wWin)·(29·10⁻⁹ + 2⁻²⁸)`**, with the
context's `synthEps` table the certified per-depth error. -/
theorem printed_budget_le (fuel : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, name ∉ locNames → c.lookupVar name = (v name : ℂ))
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k) :
    (SExpr.evalF iqRow_defs fuel c headBound).re ≤
      ((v "w0" + v "nWin" * v "wWin" : ℕ) : ℝ) * (29 / 10 ^ 9 + 1 / 2 ^ 28) := by
  rw [headBound_value iqRow_defs fuel c (v "nWin") (v "wWin") (v "w0") (v "nb")
    (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide)),
    show (fun k ↦ (c.lookupArr "synthEps" k).re) = ctDepthEps from funext hsynEq]
  exact headWeight_le ctDepthEps _ ctDepthEps_prefix_le _ _ _ _

/-- At the paper's `18 + 28·16 = 466` exponent bits the printed budget is at most `2·10⁻⁵`. -/
theorem printed_budget_at_point (fuel : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, name ∉ locNames → c.lookupVar name = (v name : ℂ))
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k)
    (hw0 : v "w0" = 18) (hnW : v "nWin" = 28) (hwW : v "wWin" = 16) :
    (SExpr.evalF iqRow_defs fuel c headBound).re ≤ 2 / 10 ^ 5 := by
  refine (printed_budget_le fuel c v hv hsynEq).trans ?_
  rw [hw0, hnW, hwW]
  norm_num

/-- `exp(0.30731) ≤ 1.35977`. -/
theorem exp_30731_le : Real.exp (30731 / 100000) ≤ 135977 / 100000 :=
  exp_le_of_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- **The bound at the paper's rates**: `exp(−0.30731) · s ≥ 0.4066` for a noiseless bound
`s ≥ 0.55297`. -/
theorem iq_value (s : ℝ) (hs : 55297 / 100000 ≤ s) :
    (4066 : ℝ) / 10 ^ 4 ≤ Real.exp (-(30731 / 100000)) * s :=
  le_exp_neg_mul_of_exp_le exp_30731_le (by norm_num) (by norm_num) hs

/-- **The mean success at the paper's point.**  With the mean over the masks of the probability
of a good pair before errors at least `0.553`, the rows' bounds rounded down to millionths, the
synthesis error at most `2·10⁻⁵` and the fault budget at most `0.30731`, the mean probability
that the artifact's records hold a good pair is at least `0.4066`. -/
theorem mean_at_point {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (E : ℝ) (hE : E ≤ 2 / 10 ^ 5) (g P : Ω → ℝ) (num : Ω → ℕ)
    (hnum : ∀ ω, ((10 ^ 6 : ℕ) : ℝ) * g ω < num ω + 1)
    (hrun : ∀ ω, Real.exp (-(30731 / 100000)) * ((num ω : ℝ) / (10 ^ 6 : ℕ) - E) ≤ P ω)
    (hB : (553 : ℝ) / 1000 ≤ ∑ ω, w ω * g ω) :
    (4066 : ℝ) / 10 ^ 4 ≤ ∑ ω, w ω * P ω := by
  have h := mean_success w hw0 hw1 (30731 / 100000) E (553 / 1000) (10 ^ 6) (by norm_num) g P num
    hnum hrun hB
  refine le_trans (iq_value _ ?_) h
  push_cast
  linarith

/-- **The runs at the paper's point**: if every run, whatever happened before it, fails with
probability at most `1 − 0.4066`, at most `2.46` runs are expected up to the first that reads a
good pair. -/
theorem runs_at_point (fail : ℕ → ℝ) (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤ 1 - 4066 / 10 ^ 4) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤ 246 / 100 := by
  have h := expected_runs_le 0 (4066 / 10 ^ 4) (by norm_num) fail h0
    (fun i ↦ by rw [neg_zero, Real.exp_zero, one_mul]; exact hfail i)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [neg_zero, Real.exp_zero, one_mul]
  norm_num

#verify_clean fault_clauses
#verify_clean success_probability_printed
#verify_clean success_probability_fault
#verify_clean expected_runs_printed
#verify_clean mean_success
#verify_clean printed_budget_le
#verify_clean printed_budget_at_point
#verify_clean exp_30731_le
#verify_clean iq_value
#verify_clean mean_at_point
#verify_clean runs_at_point

end FormalRV.Audit.IonQ.Compilation
