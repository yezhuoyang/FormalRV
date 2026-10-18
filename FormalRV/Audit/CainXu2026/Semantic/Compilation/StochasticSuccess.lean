import FormalRV.Audit.CainXu2026.Semantic.Compilation.PrintedSpec
import FormalRV.Descent.Passes.LocatedStochastic

/-!
# `CainXu2026.qppm` under independent stochastic faults: a success bound that stays positive

`PrintedSpec.success_probability_value` subtracts the located logical error from the noiseless
bound; once that error exceeds `1 − ehTail − 2^{−ehB} − E` the printed row proves nothing.  Under
independent stochastic faults (`Descent/Passes/LocatedStochastic.lean`: each location of the run,
whatever happened before it, runs as intended with probability at least `1 − q`), every
realisation of the artifact whose locations' budget `Σ q/(1 − q)` is at most `Λ` satisfies

    Pr[ ehRecoverable(…) ]  ≥  exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)

(`success_probability_printed`, `success_probability_fault`).  The approximation error `E`, the
printed synthesis budget, is subtracted, and the logical error multiplies.  The artifact states these obligations itself, in its `noise` block (`faults`, `success`,
`shots`; `QParamSpecPPM/Surface/NoiseSurface.lean`): `fault_clauses` shows the printed lines are the
row's, `success_probability_printed` proves the `success` line, and `expected_runs_printed` the
`shots` line (`Descent/Passes/LocatedStochastic.lean`, `expected_runs_le`).  A location may be one step, an idle
carrier-round or a whole gadget, so the run's locations are counted as the machine executes them
(a Cuccaro UMA fused to one CCZ state is one location).

The proof composes `artifact_meets_printed_spec` at zero rates for the ideal run (a located
realisation because the artifact passes the located checker: `artifact_checked`,
`locatedGround_ideal`), `success_probability_value`, and `fault_event_ge`.

`|Y+>` preparations are system requests with a preset error rate, charged as the paper charges the
Clifford operations they stand for (one code surgery at the memory rate).  At the paper's
published rates `cx_budget` bounds the budget by `43,204`: a recovery probability of about
`10⁻¹⁸⁷⁶³` for a schedule of 3,169 years.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)

/-- The row's context with the rates set to zero, the printed counts, and no idle location. -/
noncomputable def zeroCtx (F : Nat) (c : Ctx) : Ctx :=
  withLoc c 0 0 0 (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nL)
    (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nT) ((0 : Nat) : ℂ)

/-- ★ **The printed fault-free obligations are the row's.**  The noise block's `faults` line is the
paper fault model; its `success` line keeps the row's outcome less its logical-error term (the
source bound less the synthesis budget), multiplied by `exp(−Λ)`; its `shots` line's bound is that
same bound. -/
theorem fault_clauses :
    cxNoise.faults = some NoiseSurface.paperFaults ∧
      cxNoise.success = some (widen readBound CxTop.sTop.outcomes) ∧
      cxNoise.shots = some (.sub GidneyEkera2021.HoareReadoutEvent.recBound readBound) :=
  ⟨rfl, rfl, rfl⟩

/-- The printed `success` line, unfolded: `Pr[ ehRecoverable(…) ] ≥ exp(−Λ)·(recBound − E)`. -/
theorem success_line :
    cxNoise.success = some (.prPred GidneyEkera2021.HoareReadoutEvent.eventRec .ge
      (.sub GidneyEkera2021.HoareReadoutEvent.recBound readBound)) := by
  rw [fault_clauses.2.1, source_outcomes]; rfl

/-- ★★★★★★★ **The printed `success` line of `CainXu2026.qppm`, proved.**  Under the hypotheses of
`artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of the artifact with
stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the event `P` of the
printed line `Pr[ P ]  ≥  exp(-Λ) * (b)` with probability at least `exp(−Λ)·b`, from every admitted
input; `b` is the source bound less the printed synthesis budget. -/
theorem success_probability_printed
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, cxRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF cxRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds cxRow_defs (F + 6) c cxRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst cxArtifact.gadgets aenv f₀ env cxArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrlWire" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env
      cxArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      cxArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds cxRow_defs (F + 6) (zeroCtx F c) (v "dim") cxRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (P : SProp') (b : SExpr) (hP : cxNoise.success = some (.prPred P .ge b)) :
    Real.exp (-Λ) * (SExpr.evalF cxRow_defs (F + 6) (zeroCtx F c) b).re ≤
      (eventProb cxRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) P).re := by
  rw [success_line] at hP
  cases hP
  have hmeet := artifact_meets_printed_spec F env venv aenv c v T tb hv hargs hrecord hTT hTB hT hB
    hreq hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM
  obtain ⟨⟨actual, hden⟩, hrow⟩ := hmeet.2 f F' sites r hfit hsites hrec
  obtain ⟨hreqs, -, -, hwidth, -⟩ := row_clauses
  have hreq' := hreq
  rw [hreqs, row_defs] at hreq'
  have hok := artifact_checked F env aenv c v hv hargs hreq' D Bmax Rmax ab mb ma hdata
    hD hA hR hM f F' sites r hfit hsites hrec
  -- the ideal run, at zero rates, meets the printed row
  have hrs0 : (⟨0, 0, 0⟩ : LocRates).Nonneg := ⟨le_rfl, le_rfl, le_rfl⟩
  have hrow0 : LocatedRow cxRow cxRow_defs (F + 6) (zeroCtx F c) (v "dim") D
      (pool ma mb (mb + r)) cxRow_traceNormError (c_eval actual) :=
    hrow ⟨0, 0, 0⟩ hrs0 0 (c_eval actual) (locatedGround_ideal hrs0 hden hok).1
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nL)
    (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nT) ((0 : Nat) : ℂ)
  have hsucc := success_probability hrow0 ρ hvρ ha hcl
  have hL0 : (SExpr.evalF cxRow_defs (F + 6) (zeroCtx F c) lsumE).re = 0 :=
    lsumE_zero cxRow_defs (F + 6) c _ _ _
  rw [hL0, sub_zero] at hsucc
  rw [evalF_sub_any, Complex.sub_re]
  -- the event is read on a record window inside the device
  have hrecord' := hrecord
  rw [hwidth, row_defs] at hrecord'
  have hbase : c.recBase = v "ctrlWire" + 1 := by
    obtain ⟨width, hw, hcw⟩ := hrecord'
    rw [show CxTop.sTop.qWidth = some (.add (.var "ctrlWire") (.lit 1)) from rfl,
      Option.some.injEq] at hw
    subst hw
    rw [hcw, evalF_add_nat _ _ _ _ _ (v "ctrlWire") 1 (by rw [evalF_var_any, hv])
      (by rw [evalF_lit_any]), FormalRV.QParamSpec.BasisRail.toN_cast]
  have htop := (CxTop.top_req_iff (F + 6) c).mp hreq'
  have hd := outcomes_on_data F c v D hv hbase htop hdata
  obtain ⟨hde, -, -, hfo⟩ := noise_fresh
  have hd0 := (outcomesOnData_congr cxRow_defs locNames hde (F + 6) (zeroCtx F c) c hagree D _
    hfo).mpr hd
  rw [source_outcomes] at hd0
  have hw0 : (zeroCtx F c).recBase + eventWidth cxRow_defs (F + 6) (zeroCtx F c)
      GidneyEkera2021.HoareReadoutEvent.eventRec ≤ D := hd0
  have hwd : (zeroCtx F c).recBase + eventWidth cxRow_defs (F + 6) (zeroCtx F c)
      GidneyEkera2021.HoareReadoutEvent.eventRec ≤ v "dim" := by
    omega
  exact fault_event_ge hden hN hlt Λ hΛ cxRow_defs (F + 6) (zeroCtx F c)
    GidneyEkera2021.HoareReadoutEvent.eventRec hwd ρ hvρ.1 _ hsucc


/-- ★★★★★★★ **`CainXu2026.qppm` under independent stochastic faults.**  Under the hypotheses of
`artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of the artifact with
stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` recovers with probability
at least `exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)`, `E` the printed synthesis budget, from every
admitted input. -/
theorem success_probability_fault
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, cxRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF cxRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds cxRow_defs (F + 6) c cxRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst cxArtifact.gadgets aenv f₀ env cxArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrlWire" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env
      cxArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      cxArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds cxRow_defs (F + 6) (zeroCtx F c) (v "dim") cxRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (h5 : 5 ≤ v "ehL" + v "ehM") :
    Real.exp (-Λ) *
        (1 - FormalRV.Shor.EkeraHastad.Recover.ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") -
          1 / 2 ^ v "ehB" - (SExpr.evalF cxRow_defs (F + 6) (zeroCtx F c) readBound).re) ≤
      (eventProb cxRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ)
        GidneyEkera2021.HoareReadoutEvent.eventRec).re := by
  have h := success_probability_printed F env venv aenv c v T tb hv hargs hrecord hTT hTB hT hB hreq hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl _ _ success_line
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nL)
    (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nT) ((0 : Nat) : ℂ)
  have hlook : ∀ s, s ∉ locNames → (zeroCtx F c).lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  have hdefs : cxRow_defs = cxDefs := rfl
  rw [evalF_sub_any, Complex.sub_re] at h
  rw [hdefs] at h ⊢
  rwa [HoareReadoutEvent.recBound_value (F + 5) (zeroCtx F c) (v "ehM") (v "ehL") (v "ehA")
    (v "ehR0") (v "ehB") h5 (hlook _ (by decide)) (hlook _ (by decide)) (hlook _ (by decide))
    (hlook _ (by decide)) (hlook _ (by decide))] at h

/-- ★★ **The printed `shots` line of `CainXu2026.qppm`, proved.**  If every run, whatever happened
in the runs before it, fails with probability at most `1 − exp(−Λ)·b`, `b` the printed bound (as
`success_probability_printed` gives every run of the artifact under faults of budget `Λ`), the
expected number of runs up to the first that recovers is at most `1 / (exp(−Λ)·b)`. -/
theorem expected_runs_printed (F : Nat) (c : Ctx) (Λ : ℝ) (b : SExpr)
    (_hb : cxNoise.shots = some b)
    (hpos : 0 < (SExpr.evalF cxRow_defs (F + 6) (zeroCtx F c) b).re) (fail : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤ 1 - Real.exp (-Λ) * (SExpr.evalF cxRow_defs (F + 6) (zeroCtx F c) b).re) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤
        1 / (Real.exp (-Λ) * (SExpr.evalF cxRow_defs (F + 6) (zeroCtx F c) b).re) :=
  expected_runs_le Λ _ hpos fail h0 hfail

/-! ## The budget at Cain et al.'s published rates

`cx_budget` is arithmetic on stated inputs, not proved here.  The run is the whole-program
verdict of record at the paper point (listing `d6405bac`, `RESOURCE_VALIDATED`,
`99,992,048,350,300,762,000 ns`, peak `400,371` qubits, actual-services mode); its locations and
their rates:
* `4,302,573,548,813,681` rounds of `LP24` blocks (`5,278` qubits, `951,000 ns` rounds), and the
  other allocated qubit-time, `62,345,052,309,494,535,030,000` qubit-ns, in
  `12,420,872,129,873` chunks of one block-round, each `10⁻¹¹` (the paper's block error per cycle
  at physical error `10⁻³`; surgery rounds charged as memory rounds, which the paper's surgery
  data show to be optimistic);
* `11,078,678,128` CCZ states at `28·(2·10⁻⁶)² = 1.12·10⁻¹⁰`, and `25,606,545` `|T>` states at the
  `T̄` rate `2·10⁻⁶`: a synthesized rotation of depth `e` walks the certified word of depth `e`
  (`Rotation_synthesis.word`), whatever `tSynth[e]` the inputs declare, so the listing walks the
  words' `π/8` items, which `compiler/analysis/system_sensitivity/shot_count.ml` counts on the
  installed QEC program at the paper point (`export_hierarchy.exe --state-counts`, `T_listing`;
  its CCZ requests equal the verdict's).  The VM's count, `90,785,625`, bounds each word by its
  length.  The paper point declared `tSynth` = `94` at depths 4–30 and `0` above until
  2026-10-18 (finding F83, docs/design/QEC_TO_SYS_PASSES.md); it now declares the words' counts,
  so the QEC program requests these `25,606,545` too;
* `4,897,813,081` `|Y+>` preparations (the VM's `S` count, one per `|Y+>` encoder of the recorded
  listing).  A `|Y+>` state is a system request with a preset error rate; the paper absorbs
  Clifford operations into Pauli-product measurements charged at the memory rate, so the preset is
  one code surgery, `⌈2d/3⌉ = 14` cycles at `d = 20`, at the block's `10⁻¹¹` per cycle.
The budget is at most `43,204`, so `success_probability_printed` gives a recovery probability of at
least `exp(−43,204) · 0.9897`, about `10⁻¹⁸⁷⁶³`. -/

noncomputable def cxRateBlock : ℝ := 1 / 10 ^ 11
noncomputable def cxRateCCZ : ℝ := 112 / 10 ^ 12
noncomputable def cxRateT : ℝ := 2 / 10 ^ 6
/-- One `|Y+>` request: one code surgery's 14 cycles at the block rate. -/
noncomputable def cxRateY : ℝ := 14 / 10 ^ 11

/-- The rate caps of the recorded run's locations. -/
noncomputable def cxCaps : List ℝ :=
  List.replicate (4302573548813681 + 12420872129873) cxRateBlock ++
    List.replicate 11078678128 cxRateCCZ ++ List.replicate 25606545 cxRateT ++
    List.replicate 4897813081 cxRateY

theorem cx_caps_mem : ∀ c ∈ cxCaps, 0 ≤ c ∧ c < 1 := by
  intro c hc
  simp only [cxCaps, List.mem_append, List.mem_replicate] at hc
  rcases hc with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · unfold cxRateBlock; norm_num
  · unfold cxRateCCZ; norm_num
  · unfold cxRateT; norm_num
  · unfold cxRateY; norm_num

/-- ★ **The budget of the recorded run's locations** is at most `43,204`. -/
theorem cx_budget : (cxCaps.map (fun q ↦ q / (1 - q))).sum ≤ 43204 := by
  rw [cxCaps, List.map_append, List.map_append, List.map_append, List.sum_append,
    List.sum_append, List.sum_append, budget_replicate, budget_replicate, budget_replicate,
    budget_replicate]
  unfold cxRateBlock cxRateCCZ cxRateT cxRateY
  norm_num

#verify_clean fault_clauses
#verify_clean success_probability_printed
#verify_clean expected_runs_printed
#verify_clean success_probability_fault
#verify_clean cx_caps_mem
#verify_clean cx_budget

end FormalRV.Audit.CainXu2026.Compilation
