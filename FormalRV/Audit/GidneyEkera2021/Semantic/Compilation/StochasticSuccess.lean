import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.PrintedSpec
import FormalRV.Descent.Passes.Noise.StochasticValue

/-!
# `GE2021.qppm` under independent stochastic faults: a success bound that stays positive

`PrintedSpec.success_probability_value` subtracts the located logical error from the noiseless
bound; once that error exceeds `1 − ehTail − 2^{−ehB} − E` the printed row proves nothing.  Under
independent stochastic faults (`FormalRV/Descent/Passes/Noise/LocatedStochastic.lean`: each location
of the run, whatever happened before it, runs as intended with probability at least `1 − q`), the
run keeps its fault-free branch, and every realisation of the artifact whose locations' budget
`Σ q/(1 − q)` is at most `Λ` satisfies

    Pr[ ehRecoverable(…) ]  ≥  exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)

(`success_probability_printed`, `success_probability_with_faults`).  Both errors are charged: the
approximation error `E`, the printed synthesis budget, is subtracted, and the logical error
multiplies.  The artifact states these obligations itself, in its `noise` block (`faults`,
`success`, `shots`; `QParamSpecPPM/Surface/NoiseSurface.lean`): `fault_clauses` shows the printed
lines are the row's, `success_probability_printed` proves the `success` line, and
`expected_runs_printed` the `shots` line (`FormalRV/Descent/Passes/Noise/LocatedStochastic.lean`,
`expected_runs_le`).  A location may be one step,
an idle carrier-round or a whole gadget, so the run's locations are counted as the machine
executes them (a Cuccaro UMA fused to one CCZ state is one location).  The event is read in the
row's context with the rates set to zero (`zeroCtx`); it reads no rate.

The proof composes `artifact_meets_printed_spec` at zero rates for the ideal run (a located
realisation because the artifact passes the located checker: `artifact_checked`,
`locatedGround_ideal`), `success_probability_value`, and `fault_event_ge`.

The shot count is proved here, at the `.qppm` layer: the layers below are assumed to realise its
rates and supply only the time of an attempt.  At the paper's published rates, over the `.qppm`'s
own locations and its idle locations for the System row's time, `ge_budget` and `ge_value` give
recovery a probability of at least `5.88·10⁻⁶` per run.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Compilation

open FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.SharedGadgets
open FormalRV.QParam.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)

/-- The row's context with the rates set to zero, the printed counts, and no idle location. -/
noncomputable def zeroCtx (F : Nat) (c : Ctx) : Ctx :=
  withLoc c 0 0 0 (SExpr.evalF geNoise.defs (F + 6) c geNoise.nL)
    (SExpr.evalF geNoise.defs (F + 6) c geNoise.nT) ((0 : Nat) : ℂ)

/-- **The printed fault-free obligations are the row's.**  The noise block's `faults` line is the
paper fault model; its `success` line keeps the row's outcome less its logical-error term (the
source bound less the synthesis budget), multiplied by `exp(−Λ)`; its `shots` line's bound is that
same bound. -/
theorem fault_clauses :
    geNoise.faults = some NoiseSurface.paperFaults ∧
      geNoise.success = some (widen readBound FullState.newTop.outcomes) ∧
      geNoise.shots = some (.sub HoareReadoutEvent.recBound readBound) :=
  ⟨rfl, rfl, rfl⟩

/-- The printed `success` line, unfolded: `Pr[ ehRecoverable(…) ] ≥ exp(−Λ)·(recBound − E)`. -/
theorem success_line :
    geNoise.success = some (.prPred HoareReadoutEvent.eventRec .ge
      (.sub HoareReadoutEvent.recBound readBound)) := by
  rw [fault_clauses.2.1, source_outcomes]; rfl

/-- **The printed `success` line of `GE2021.qppm`, proved.**  Under the hypotheses of
`artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of the artifact with
stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the event `P` of the
printed line `Pr[ P ]  ≥  exp(-Λ) * (b)` with probability at least `exp(−Λ)·b`, from every admitted
input; `b` is the source bound less the printed synthesis budget. -/
theorem success_probability_printed
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, geRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF geRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds geRow_defs (F + 6) c geRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst geArtifact.gadgets aenv f₀ env geArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      geArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) geArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      geArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds geRow_defs (F + 6) (zeroCtx F c) (v "dim") geRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (P : SProp') (b : SExpr) (hP : geNoise.success = some (.prPred P .ge b)) :
    Real.exp (-Λ) * (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) b).re ≤
      (eventProb geRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) P).re := by
  rw [success_line] at hP
  cases hP
  have hmeet := artifact_meets_printed_spec F env venv aenv c v T tb hv hargs hrecord hTT hTB hT hB
    hreq hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM
  obtain ⟨⟨actual, hden⟩, hrow⟩ := hmeet.2 f F' sites r hfit hsites hrec
  obtain ⟨hreqs, -, -, hwidth, -⟩ := row_clauses
  have hreq' := hreq
  rw [hreqs, row_defs] at hreq'
  have hok := artifact_checked F env aenv c v T tb hv hargs hT hB hreq' D Bmax Rmax ab mb ma
    hdata hD hA hR hM f F' sites r hfit hsites hrec
  -- the ideal run, at zero rates, meets the printed row
  have hrs0 : (⟨0, 0, 0⟩ : LocRates).Nonneg := ⟨le_rfl, le_rfl, le_rfl⟩
  have hrow0 : NoisyRow geRow geRow_defs (F + 6) (zeroCtx F c) (v "dim") D
      (pool ma mb (mb + r)) geRow_traceNormError (c_eval actual) :=
    hrow ⟨0, 0, 0⟩ hrs0 0 (c_eval actual) (locatedGround_ideal hrs0 hden hok).1
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF geNoise.defs (F + 6) c geNoise.nL)
    (SExpr.evalF geNoise.defs (F + 6) c geNoise.nT) ((0 : Nat) : ℂ)
  have hsucc := success_probability hrow0 ρ hvρ ha hcl
  have hL0 : (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) SpecText.programLterm).re = 0 :=
    lsumE_zero geRow_defs (F + 6) c _ _ _
  rw [hL0, sub_zero] at hsucc
  rw [evalF_sub_any, Complex.sub_re]
  -- the event is read on a record window inside the device
  have hrecord' := hrecord
  rw [hwidth, row_defs] at hrecord'
  have hbase : c.recBase = v "ctrl" + 1 := by
    obtain ⟨width, hw, hcw⟩ := hrecord'
    rw [show FullState.newTop.qWidth = some (.add (.var "ctrl") (.lit 1)) from rfl,
      Option.some.injEq] at hw
    subst hw
    rw [hcw, evalF_add_nat _ _ _ _ _ (v "ctrl") 1 (by rw [evalF_var_any, hv])
      (by rw [evalF_lit_any]), toN_natCast]
  have Rq := FormalRV.Audit.GidneyEkera2021.Runway.rw_req_of_requires F c v T tb hv hT hB hreq'
  have hd := outcomes_on_data F c v T tb D hv hbase Rq hdata
  obtain ⟨hde, -, -, hfo⟩ := noise_fresh
  have hd0 := (outcomesOnData_congr geRow_defs locNames hde (F + 6) (zeroCtx F c) c hagree D _
    hfo).mpr hd
  rw [source_outcomes] at hd0
  have hw0 : (zeroCtx F c).recBase +
      eventWidth geRow_defs (F + 6) (zeroCtx F c) HoareReadoutEvent.eventRec ≤ D := hd0
  have hwd : (zeroCtx F c).recBase +
      eventWidth geRow_defs (F + 6) (zeroCtx F c) HoareReadoutEvent.eventRec ≤ v "dim" := by
    omega
  exact fault_event_ge hden hN hlt Λ hΛ geRow_defs (F + 6) (zeroCtx F c)
    HoareReadoutEvent.eventRec hwd ρ hvρ.1 _ hsucc

/-- **`GE2021.qppm` under independent stochastic faults, evaluated.**  The printed
`success` line with its source bound read: the run recovers with probability at least
`exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)`, `E` the printed synthesis budget. -/
theorem success_probability_with_faults
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, geRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF geRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds geRow_defs (F + 6) c geRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst geArtifact.gadgets aenv f₀ env geArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      geArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) geArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      geArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds geRow_defs (F + 6) (zeroCtx F c) (v "dim") geRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (h5 : 5 ≤ v "ehL" + v "ehM") :
    Real.exp (-Λ) *
        (1 - FormalRV.Shor.EkeraHastad.Recover.ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") -
          1 / 2 ^ v "ehB" - (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) readBound).re) ≤
      (eventProb geRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ)
        HoareReadoutEvent.eventRec).re := by
  have h := success_probability_printed F env venv aenv c v T tb hv hargs hrecord hTT hTB hT hB
    hreq hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec
    N qs hN hlt Λ hΛ ρ hvρ ha hcl _ _ success_line
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF geNoise.defs (F + 6) c geNoise.nL)
    (SExpr.evalF geNoise.defs (F + 6) c geNoise.nT) ((0 : Nat) : ℂ)
  have hlook : ∀ s, s ∉ locNames → (zeroCtx F c).lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  rw [evalF_sub_any, Complex.sub_re] at h
  rw [row_defs, FormalRV.Audit.GidneyEkera2021.Runway.newDefs_eq_geDefs] at h ⊢
  rwa [HoareReadoutEvent.recBound_value (F + 5) (zeroCtx F c) (v "ehM") (v "ehL") (v "ehA")
    (v "ehR0") (v "ehB") h5 (hlook _ (by decide)) (hlook _ (by decide)) (hlook _ (by decide))
    (hlook _ (by decide)) (hlook _ (by decide))] at h

/-- **The printed `shots` line of `GE2021.qppm`, proved.**  If every run, whatever happened in
the runs before it, fails with probability at most `1 − exp(−Λ)·b`, `b` the printed bound (as
`success_probability_printed` gives every run of the artifact under faults of budget `Λ`), the
expected number of runs up to the first that recovers is at most `1 / (exp(−Λ)·b)`. -/
theorem expected_runs_printed (F : Nat) (c : Ctx) (Λ : ℝ) (b : SExpr)
    (_hb : geNoise.shots = some b)
    (hpos : 0 < (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) b).re) (fail : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤ 1 - Real.exp (-Λ) *
    (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) b).re) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤
        1 / (Real.exp (-Λ) * (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) b).re) :=
  expected_runs_le Λ _ hpos fail h0 hfail

/-! ## The bound at Gidney–Ekerå 2021's published rates

`ge_budget` and `ge_value` are arithmetic on stated inputs, not proved here.  The shot count is
proved at the `.qppm` layer: its locations are the installed `.qppm`'s, at the paper's published
rates (Sec. 2.13 and `anc/estimate_costs.py`), as
`compiler/analysis/system_sensitivity/shot_count.ml` reads them
(`export_hierarchy.exe --expected-attempts`).  The layers below are assumed to realise these rates
and supply only the time of an attempt; here, that of the System row, the written deadline
`1,224,263,449,561,664 ns` = 14.17 days of the VM-validated listing on the machine of the
seven-audit standard (`Resource/Reports/HierarchicalRuntime/GE2021.system.json`):
* the `.qppm`'s printed counts: `N_L = 9,688,187,154,868` logical measurements and `|Y+>`
  preparations, each one logical measurement's `d = 27` rounds at the memory rate, `27·10⁻¹⁵`; and
  `2,714,641,288` CCZ-type states, one per Toffoli, and `25,606,545` `|T>` states (the synthesized
  rotations') at `5.44·10⁻¹¹` (the paper's `5.4323·10⁻¹¹` per CCZ or 2T state, rounded up).  Each
  Cuccaro `UMA` takes one `|AutoCCZ>` state since `S-ACCX-OPEN`
  (`docs/design/CCZ_SELECTION_PASS.md` §8.16); before it, `1,085,014,544` of them were seven-`T`
  bodies and `Λ` was `12.4411`;
* its idle locations `N_I = V`, one logical carrier for one round of the paper's `1 µs` cycle:
  the program's `9,493` `d = 27` surface blocks for the attempt, `11,621,932,926,688,877` rounds at
  `10⁻¹⁵`.
The noiseless bound is `1 − ehTail − 2^{−ehB} − E ≥ 0.9897` (`1 − ehTail − 2^{−ehB} ≥ 0.99` at the
paper point, `PaperPointRequires.success_bound_at_point`, less the synthesis budget).  With these,
`success_probability_printed` at `Λ = 12.0326` gives recovery a probability of at least
`5.88·10⁻⁶` per run (`ge_value`), so at most `1.71·10⁵` runs are expected
(`expected_runs_printed`).  The blocks' idle rounds are `11.622` of `Λ`. -/

noncomputable def geRateBlock : ℝ := 1 / 10 ^ 15
noncomputable def geRateMagic : ℝ := 544 / 10 ^ 13
/-- One logical measurement or `|Y+>` preparation: `d = 27` rounds at the memory rate. -/
noncomputable def geRateL : ℝ := 27 / 10 ^ 15

/-- The rate caps of the `.qppm`'s locations over the System row's time. -/
noncomputable def geCaps : List ℝ :=
  capsOf [(11621932926688877, geRateBlock), (2714641288 + 25606545, geRateMagic),
    (9688187154868, geRateL)]

/-- Every rate cap of the `.qppm`'s locations lies in `[0, 1)`. -/
theorem ge_caps_mem : ∀ c ∈ geCaps, 0 ≤ c ∧ c < 1 :=
  capsOf_mem (by norm_num [geRateBlock, geRateMagic, geRateL])

/-- **The budget of the `.qppm`'s locations** is at most `12.0326`. -/
theorem ge_budget : (geCaps.map (fun q ↦ q / (1 - q))).sum ≤ 120326 / 10000 := by
  rw [geCaps, capsOf_budget]; norm_num [geRateBlock, geRateMagic, geRateL]

/-- `exp(0.0326) ≤ 1.0332`. -/
theorem exp_326_le : Real.exp (326 / 10000) ≤ 10332 / 10000 :=
  exp_le_of_taylor (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- **The bound at the published rates**: `exp(−12.0326) · s ≥ 5.88·10⁻⁶` for a noiseless bound
`s ≥ 0.9897`. -/
theorem ge_value (s : ℝ) (hs : 9897 / 10000 ≤ s) :
    (588 : ℝ) / 10 ^ 8 ≤ Real.exp (-(120326 / 10000)) * s :=
  le_exp_neg_mul_of_exp_le (exp_nat_add_le (n := 12) (by norm_num) exp_326_le) (by norm_num)
    (by norm_num) hs

#verify_clean fault_clauses
#verify_clean success_probability_printed
#verify_clean expected_runs_printed
#verify_clean success_probability_with_faults
#verify_clean ge_caps_mem
#verify_clean ge_budget
#verify_clean exp_326_le
#verify_clean ge_value

end FormalRV.Audit.GidneyEkera2021.Compilation
