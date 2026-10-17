import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.PrintedSpec
import FormalRV.Descent.Passes.LocatedStochastic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `GE2021.qppm` under independent stochastic faults: a success bound that stays positive

`PrintedSpec.success_probability_value` subtracts the located logical error from the noiseless
bound; once that error exceeds `1 − ehTail − 2^{−ehB} − E` the printed row proves nothing.  Under
independent stochastic faults (`Descent/Passes/LocatedStochastic.lean`: each location of the run,
whatever happened before it, runs as intended with probability at least `1 − q`), the run keeps
its fault-free branch, and every realisation of the artifact whose locations' budget
`Σ q/(1 − q)` is at most `Λ` satisfies

    Pr[ ehRecoverable(…) ]  ≥  exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)

(`success_probability_printed`, `success_probability_fault`).  Both errors are charged: the
approximation error `E`, the printed synthesis budget, is subtracted, and the logical error
multiplies.  The artifact states these obligations itself, in its `noise` block (`faults`,
`success`, `shots`; `QParamSpecPPM/Surface/NoiseSurface.lean`): `fault_clauses` shows the printed
lines are the row's, `success_probability_printed` proves the `success` line, and
`expected_runs_printed` the `shots` line (`Descent/Passes/LocatedStochastic.lean`,
`expected_runs_le`).  A location may be one step,
an idle carrier-round or a whole gadget, so the run's locations are counted as the machine
executes them (a Cuccaro UMA fused to one CCZ state is one location).  The event is read in the
row's context with the rates set to zero (`zeroCtx`); it reads no rate.

The proof composes `artifact_meets_printed_spec` at zero rates for the ideal run (a located
realisation because the artifact passes the located checker: `artifact_checked`,
`locatedGround_ideal`), `success_probability_value`, and `fault_event_ge`.

`|Y+>` preparations are system requests with a preset error rate, charged as the paper charges the
Clifford operations they stand for (one logical measurement's rounds at the memory rate).  At the
paper's published rates `ge_budget` and `ge_value` give recovery a probability of at least
`9.41·10⁻⁶` per run of the 14.23-day listing of record.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)

/-- The row's context with the rates set to zero, the printed counts, and no idle location. -/
noncomputable def zeroCtx (F : Nat) (c : Ctx) : Ctx :=
  withLoc c 0 0 0 (SExpr.evalF geNoise.defs (F + 6) c geNoise.nL)
    (SExpr.evalF geNoise.defs (F + 6) c geNoise.nT) ((0 : Nat) : ℂ)

/-- ★ **The printed fault-free obligations are the row's.**  The noise block's `faults` line is the
paper fault model; its `success` line keeps the row's outcome less its logical-error term (the
source bound less the synthesis budget), multiplied by `exp(−Λ)`; its `shots` line's bound is that
same bound. -/
theorem fault_clauses :
    geNoise.faults = some NoiseSurface.paperFaults ∧
      geNoise.success = some (widen readBound GEFullStatePilot.newTop.outcomes) ∧
      geNoise.shots = some (.sub HoareReadoutEvent.recBound readBound) :=
  ⟨rfl, rfl, rfl⟩

/-- The printed `success` line, unfolded: `Pr[ ehRecoverable(…) ] ≥ exp(−Λ)·(recBound − E)`. -/
theorem success_line :
    geNoise.success = some (.prPred HoareReadoutEvent.eventRec .ge
      (.sub HoareReadoutEvent.recBound readBound)) := by
  rw [fault_clauses.2.1, source_outcomes]; rfl

/-- ★★★★★★★ **The printed `success` line of `GE2021.qppm`, proved.**  Under the hypotheses of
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
  have hrow0 : LocatedRow geRow geRow_defs (F + 6) (zeroCtx F c) (v "dim") D
      (pool ma mb (mb + r)) geRow_traceNormError (c_eval actual) :=
    hrow ⟨0, 0, 0⟩ hrs0 0 (c_eval actual) (locatedGround_ideal hrs0 hden hok).1
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF geNoise.defs (F + 6) c geNoise.nL)
    (SExpr.evalF geNoise.defs (F + 6) c geNoise.nT) ((0 : Nat) : ℂ)
  have hsucc := success_probability hrow0 ρ hvρ ha hcl
  have hL0 : (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) lsumE).re = 0 :=
    lsumE_zero geRow_defs (F + 6) c _ _ _
  rw [hL0, sub_zero] at hsucc
  rw [evalF_sub_any, Complex.sub_re]
  -- the event is read on a record window inside the device
  have hrecord' := hrecord
  rw [hwidth, row_defs] at hrecord'
  have hbase : c.recBase = v "ctrl" + 1 := by
    obtain ⟨width, hw, hcw⟩ := hrecord'
    rw [show GEFullStatePilot.newTop.qWidth = some (.add (.var "ctrl") (.lit 1)) from rfl,
      Option.some.injEq] at hw
    subst hw
    rw [hcw, evalF_add_nat _ _ _ _ _ (v "ctrl") 1 (by rw [evalF_var_any, hv])
      (by rw [evalF_lit_any]), FormalRV.QParamSpec.BasisRail.toN_cast]
  have Rq := GERunway.rw_req_of_requires F c v T tb hv hT hB hreq'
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

/-- ★★★★★★★ **`GE2021.qppm` under independent stochastic faults, evaluated.**  The printed
`success` line with its source bound read: the run recovers with probability at least
`exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)`, `E` the printed synthesis budget. -/
theorem success_probability_fault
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
  rw [row_defs, GERunway.newDefs_eq_geDefs] at h ⊢
  rwa [HoareReadoutEvent.recBound_value (F + 5) (zeroCtx F c) (v "ehM") (v "ehL") (v "ehA")
    (v "ehR0") (v "ehB") h5 (hlook _ (by decide)) (hlook _ (by decide)) (hlook _ (by decide))
    (hlook _ (by decide)) (hlook _ (by decide))] at h

/-- ★★ **The printed `shots` line of `GE2021.qppm`, proved.**  If every run, whatever happened in
the runs before it, fails with probability at most `1 − exp(−Λ)·b`, `b` the printed bound (as
`success_probability_printed` gives every run of the artifact under faults of budget `Λ`), the
expected number of runs up to the first that recovers is at most `1 / (exp(−Λ)·b)`. -/
theorem expected_runs_printed (F : Nat) (c : Ctx) (Λ : ℝ) (b : SExpr)
    (_hb : geNoise.shots = some b)
    (hpos : 0 < (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) b).re) (fail : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤ 1 - Real.exp (-Λ) * (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) b).re) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤
        1 / (Real.exp (-Λ) * (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) b).re) :=
  expected_runs_le Λ _ hpos fail h0 hfail

/-! ## The bound at Gidney–Ekerå 2021's published rates

`ge_budget` and `ge_value` are arithmetic on stated inputs, not proved here.  The run is the listing
of record `GE2021.sysprog`, the paper point `Resource/Reports/PaperPoint`: the title-estimate machine
`Resource/Inputs/RuntimeGap/paper_title.machine` and `Resource/Inputs/RuntimeGap/execution.inputs`;
VM verdict `RESOURCE_VALIDATED` in default mode with `--require-specs`, `1,229,886,185,045,626 ns` =
14.23 days, peak `17,737,805` qubits.  Its locations, from the VM's location counters, and their
rates (the paper's error law, Sec. 2.13 and `anc/estimate_costs.py`):
* `10,874,530,804,419,853` rounds of the maintained `d = 27` surface blocks (`1,075 ns` rounds),
  and the other allocated qubit-time, `422,272,223,421,452,117,674` qubit-ns, in
  `538,835,899,347,883` chunks of one block-round (`729` qubits, `1,075 ns`), `10⁻¹⁵` each;
* `2,714,641,288` CCZ-type states and `25,606,545` `|T>` states at `5.44·10⁻¹¹` (the paper's
  `5.4323·10⁻¹¹` per CCZ or 2T state, rounded up).  The listing walks the certified synthesis word
  of each rotation's depth (`Rotation_synthesis.word`), whose `π/8` items are the declared
  `tSynth[e]`, so its `|T>` states are the QEC program's requests
  (`compiler/analysis/system_sensitivity/shot_count.ml`, `listing_t_states`); the VM's count,
  `90,785,625`, bounds each word by its length;
* `3,263,976,709` `|Y+>` preparations (the VM's `magic |Y+>` count: a `|Y+>` state is a system
  request served by a factory contract with a preset error rate).  The paper charges every board
  cell every cycle whatever it does, so the operations a `|Y+>` state stands for cost their rounds at
  the memory rate, and the preset is one logical measurement: `d = 27` rounds of `10⁻¹⁵`.
The noiseless bound is `1 − ehTail − 2^{−ehB} − E ≥ 0.9897` (`1 − ehTail − 2^{−ehB} ≥ 0.99` at the
paper point, `PaperPointRequires.success_bound_at_point`, less the synthesis budget).  With these,
`success_probability_printed` at `Λ = 11.563` gives recovery a probability of at least
`9.41·10⁻⁶` per run (`ge_value`), so at most `1.063·10⁵` runs are expected
(`expected_runs_printed`). -/

noncomputable def geRateBlock : ℝ := 1 / 10 ^ 15
noncomputable def geRateMagic : ℝ := 544 / 10 ^ 13
/-- One `|Y+>` request: one logical measurement's `d = 27` rounds at the memory rate. -/
noncomputable def geRateY : ℝ := 27 / 10 ^ 15

/-- The rate caps of the recorded run's locations. -/
noncomputable def geCaps : List ℝ :=
  List.replicate (10874530804419853 + 538835899347883) geRateBlock ++
    List.replicate (2714641288 + 25606545) geRateMagic ++
    List.replicate 3263976709 geRateY

theorem ge_caps_mem : ∀ c ∈ geCaps, 0 ≤ c ∧ c < 1 := by
  intro c hc
  simp only [geCaps, List.mem_append, List.mem_replicate] at hc
  rcases hc with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · unfold geRateBlock; norm_num
  · unfold geRateMagic; norm_num
  · unfold geRateY; norm_num

/-- ★ **The budget of the recorded run's locations** is at most `11.563`. -/
theorem ge_budget : (geCaps.map (fun q ↦ q / (1 - q))).sum ≤ 11563 / 1000 := by
  rw [geCaps, List.map_append, List.map_append, List.sum_append, List.sum_append,
    budget_replicate, budget_replicate, budget_replicate]
  unfold geRateBlock geRateMagic geRateY
  norm_num

/-- `exp(0.563) ≤ 1.7560`. -/
theorem exp_563_le : Real.exp (563 / 1000) ≤ 17560 / 10000 := by
  have hb := Real.exp_bound (x := 563 / 1000) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (n := 10) (by norm_num)
  have hb2 := (abs_le.mp hb).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb2
  linarith

/-- ★★ **The bound at the published rates**: `exp(−11.563) · s ≥ 9.41·10⁻⁶` for a noiseless bound
`s ≥ 0.9897`. -/
theorem ge_value (s : ℝ) (hs : 9897 / 10000 ≤ s) :
    (941 : ℝ) / 10 ^ 8 ≤ Real.exp (-(11563 / 1000)) * s := by
  have hpos : 0 < Real.exp (11563 / 1000) := Real.exp_pos _
  have hE : Real.exp (11563 / 1000) ≤ 2.7182818286 ^ 11 * (17560 / 10000) := by
    have e : Real.exp (11563 / 1000) = Real.exp 1 ^ 11 * Real.exp (563 / 1000) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    rw [e]
    have h11 : Real.exp 1 ^ 11 ≤ 2.7182818286 ^ 11 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
    exact mul_le_mul h11 exp_563_le (Real.exp_pos _).le (by positivity)
  have hK : (941 : ℝ) / 10 ^ 8 ≤ 9897 / 10000 * (Real.exp (11563 / 1000))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc (941 : ℝ) / 10 ^ 8 * Real.exp (11563 / 1000)
        ≤ 941 / 10 ^ 8 * (2.7182818286 ^ 11 * (17560 / 10000)) :=
          mul_le_mul_of_nonneg_left hE (by norm_num)
      _ ≤ 9897 / 10000 := by norm_num
  rw [Real.exp_neg]
  calc (941 : ℝ) / 10 ^ 8 ≤ 9897 / 10000 * (Real.exp (11563 / 1000))⁻¹ := hK
    _ ≤ (Real.exp (11563 / 1000))⁻¹ * s := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpos.le)

#verify_clean fault_clauses
#verify_clean success_probability_printed
#verify_clean expected_runs_printed
#verify_clean success_probability_fault
#verify_clean ge_caps_mem
#verify_clean ge_budget
#verify_clean exp_563_le
#verify_clean ge_value

end FormalRV.Audit.GidneyEkera2021.Compilation
