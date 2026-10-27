import FormalRV.Audit.Zhou2025.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.Zhou2025.Semantic.Composition.Top
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.StochasticSuccess
import FormalRV.Shor.Witness.RSA2048

/-!
# `Zhou2025.qppm` under independent stochastic faults, and the bound at Table II

`PrintedSpec.success_probability_value` subtracts the located logical error from the noiseless
bound.  Under independent stochastic faults (`Descent/Passes/LocatedStochastic.lean`: each location
of the run, whatever happened before it, runs as intended with probability at least `1 − q`),
every realisation of the artifact whose locations' budget `Σ q/(1 − q)` is at most `Λ` satisfies

    Pr[ ehRecoverable(…) ]  ≥  exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)

(`success_probability_printed`, `success_probability_fault`): the approximation error `E`, the
printed synthesis budget of the recycled-window readout, is subtracted, and the logical error
multiplies.  The artifact states these obligations in its `noise` block (`faults`, `success`,
`shots`); `fault_clauses` shows the printed lines are the row's.  The source contract is proved
(`Driver.source_contract`, the recycled-window driver's semantic proof); `source_holds` reads it
off the row's own premises, so no theorem here assumes it: `artifact_meets_row` is
`artifact_meets_printed_spec` without it.

## The numbers at Table II

* `guard_at_point`: at Table II the padding guard of the source `requires` holds at `ehB = 7` for
  every modulus `N ≥ 2^2047` (the coset-index floor is at most `2^13`); at the RSA-2048 witness
  (`J0 = 7402`) `ehB = 8` fails it.
* `noiseless_at_point`: at Ekerå–Håstad's `ℓ = 1003`, `m = 1023`, `A = 2^1030`, `r₀ = 2^1006` (as
  GE2021's paper point) and `ehB = 7`, `1 − ehTail − 2^{−7} − 10^{−4} ≥ 0.9879`.
* `printed_budget_at_point`: with the context's `synthEps` the certified per-depth error
  (`ctDepthEps`), the printed `E` is at most `10^{−4}` (`3029` bits, each at most
  `29·10⁻⁹ + 2⁻²⁸`).
* `zh_budget`, `zh_value`: the locations of the listing of record `Zhou2025.sysprog` at the paper
  point (VM verdict `RESOURCE_VALIDATED`, 378,129,354,174,176,400 ns = 4,376 days,
  `Resource/Reports/PaperPoint/vm.json`; every Toffoli through one `|AutoCCZ>`), at the paper's
  rates, give `Λ ≤ 4.03`, and then the run recovers with probability at least `0.0175`.

The location counts and the rates are stated inputs, not proved here:
* `3,907,808,077,122,805` rounds of the maintained `d = 27` blocks (`1,003,000 ns` rounds) and the
  other allocated qubit-time, `6,566,072,113,270,989,319,000` qubit-ns, in `8,980,017,578,638`
  chunks of one block-round (`729` qubits), at `10⁻¹⁵` each: the paper's law
  `C·Λ_p^{−(d+1)/2}` with `C = 0.1`, `Λ_p = 10` (Sec. 3.4), GE2021's `geRateBlock`.  Rounds that
  carry a transversal gate are charged at this memory rate; the paper's Eq. (4) charges a CNOT
  `1.73·10⁻¹⁴` at one CNOT per round, and charging every block-round at that rate gives
  `Λ ≈ 58` and no useful bound;
* `6,902,206,416` `|AutoCCZ>` states (one per Toffoli) and `30,279,832` `|T>` states at the paper's
  per-CCZ target `1.6·10⁻¹¹` (Sec. 3.6); the `|T>` states of the readout's rotations are charged as
  CCZ states;
* `6,812,096,143` `|Y+>` preparations at one logical measurement's `d = 27` rounds of `10⁻¹⁵`,
  GE2021's `geRateL`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Zhou2025.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.Zhou2025.Semantic (zhDefs zhTop zhou_resource_definitions)
open FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent (recBound recBound_value)
open FormalRV.Audit.ReadBaseEvent (eventRec)
open FormalRV.Audit.GidneyEkera2021.Compilation (geRateBlock geRateL)

/-- The row's context with the rates set to zero, the printed counts, and no idle location. -/
noncomputable def zeroCtx (F : Nat) (c : Ctx) : Ctx :=
  withLoc c 0 0 0 (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL)
    (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT) ((0 : Nat) : ℂ)

/-- ★ **The printed fault-free obligations are the row's.**  The noise block's `faults` line is the
paper fault model; its `success` line keeps the row's outcome less its logical-error term (the
source bound less the synthesis budget), multiplied by `exp(−Λ)`; its `shots` line's bound is that
same bound. -/
theorem fault_clauses :
    zhNoise.faults = some NoiseSurface.paperFaults ∧
      zhNoise.success = some (widen recycledBound zhTop.outcomes) ∧
      zhNoise.shots = some (.sub recBound recycledBound) :=
  ⟨rfl, rfl, rfl⟩

/-- The printed `success` line, unfolded: `Pr[ ehRecoverable(…) ] ≥ exp(−Λ)·(recBound − E)`. -/
theorem success_line :
    zhNoise.success = some (.prPred eventRec .ge (.sub recBound recycledBound)) := by
  rw [fault_clauses.2.1, source_outcomes]; rfl

/-- ★★★ **The source contract, from the row's own premises**: its `requires`, its tables and its
record base (`Driver.source_contract`, read through the printed row's clauses). -/
theorem source_holds (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, zhRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF zhRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds zhRow_defs (F + 6) c zhRow.requires) :
    SourceContract F env aenv c (v "dim") := by
  obtain ⟨hreqs, -, -, hwidth, -⟩ := row_clauses
  rw [hreqs, row_defs] at hreq
  rw [hwidth, row_defs] at hrecord
  exact Driver.source_contract F env [] aenv c v T tb hv hargs hrecord hTT hTB hT hB hreq

/-- ★★★★★★★★ **`Zhou2025.qppm` meets its own printed `spec program:` row on a machine with
located logical errors**: `artifact_meets_printed_spec`, the source contract discharged. -/
theorem artifact_meets_row
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, zhRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF zhRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds zhRow_defs (F + 6) c zhRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst zhArtifact.gadgets aenv f₀ env zhArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (v "dim"),
      groundDenote (ctPolicy aenv) zhArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        zhArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (v "dim") → Square (v "dim")),
      LocatedGround rs (ctPolicy aenv) zhArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        zhArtifact.prog N V →
      LocatedRow zhRow zhRow_defs (F + 6)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL)
          (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT) (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) zhRow_traceNormError N :=
  artifact_meets_printed_spec F env aenv c v T tb hv hargs hrecord hTT hTB hT hB hreq
    (source_holds F env aenv c v T tb hv hargs hrecord hTT hTB hT hB hreq) hsyn hwL hwT hfuel D Bmax
    Rmax ab mb ma hdata hD hA hR hM

/-- ★★★★★★★ **The printed `success` line of `Zhou2025.qppm`.**  Under
the hypotheses of `artifact_meets_printed_spec`, for a fitted footprint, every realisation `N` of
the artifact with stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the
event `P` of the printed line `Pr[ P ]  ≥  exp(-Λ) * (b)` with probability at least `exp(−Λ)·b`,
from every admitted input; `b` is the source bound less the printed synthesis budget. -/
theorem success_probability_printed
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, zhRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF zhRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds zhRow_defs (F + 6) c zhRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst zhArtifact.gadgets aenv f₀ env zhArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) zhArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      zhArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds zhRow_defs (F + 6) (zeroCtx F c) (v "dim") zhRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (P : SProp') (b : SExpr) (hP : zhNoise.success = some (.prPred P .ge b)) :
    Real.exp (-Λ) * (SExpr.evalF zhRow_defs (F + 6) (zeroCtx F c) b).re ≤
      (eventProb zhRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) P).re := by
  rw [success_line] at hP
  cases hP
  have hmeet := artifact_meets_printed_spec F env aenv c v T tb hv hargs hrecord hTT hTB hT hB
    hreq (source_holds F env aenv c v T tb hv hargs hrecord hTT hTB hT hB hreq) hsyn hwL hwT hfuel
    D Bmax Rmax ab mb ma hdata hD hA hR hM
  obtain ⟨⟨actual, hden⟩, hrow⟩ := hmeet.2 f F' sites r hfit hsites hrec
  obtain ⟨hreqs, -, -, hwidth, -⟩ := row_clauses
  have hreq' := hreq
  rw [hreqs, row_defs] at hreq'
  have hok := artifact_checked F env aenv c v hv hargs hreq' D Bmax Rmax ab mb ma hdata hD hA hR
    hM f F' sites r hfit hsites hrec
  -- the ideal run, at zero rates, meets the printed row
  have hrs0 : (⟨0, 0, 0⟩ : LocRates).Nonneg := ⟨le_rfl, le_rfl, le_rfl⟩
  have hrow0 : LocatedRow zhRow zhRow_defs (F + 6) (zeroCtx F c) (v "dim") D
      (pool ma mb (mb + r)) zhRow_traceNormError (c_eval actual) :=
    hrow ⟨0, 0, 0⟩ hrs0 0 (c_eval actual) (locatedGround_ideal hrs0 hden hok).1
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL)
    (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT) ((0 : Nat) : ℂ)
  have hsucc := success_probability hrow0 ρ hvρ ha hcl
  have hL0 : (SExpr.evalF zhRow_defs (F + 6) (zeroCtx F c) lsumE).re = 0 :=
    lsumE_zero zhRow_defs (F + 6) c _ _ _
  rw [hL0, sub_zero] at hsucc
  rw [evalF_sub_any, Complex.sub_re]
  -- the event is read on a record window inside the device
  have hrecord' := hrecord
  rw [hwidth, row_defs] at hrecord'
  have hbase := record_base F c v hv hrecord'
  have Rq := zh_req_of_requires F c v hv hreq'
  have hd := outcomes_on_data F c v D hv hbase Rq hdata
  obtain ⟨hde, -, -, hfo⟩ := noise_fresh
  have hd0 := (outcomesOnData_congr zhRow_defs locNames hde (F + 6) (zeroCtx F c) c hagree D _
    hfo).mpr hd
  rw [source_outcomes] at hd0
  have hw0 : (zeroCtx F c).recBase +
      eventWidth zhRow_defs (F + 6) (zeroCtx F c) eventRec ≤ D := hd0
  have hwd : (zeroCtx F c).recBase +
      eventWidth zhRow_defs (F + 6) (zeroCtx F c) eventRec ≤ v "dim" := by
    omega
  exact fault_event_ge hden hN hlt Λ hΛ zhRow_defs (F + 6) (zeroCtx F c) eventRec hwd ρ hvρ.1 _
    hsucc

/-- ★★★★★★★ **`Zhou2025.qppm` under independent stochastic faults, evaluated
contract.**  The printed `success` line with its source bound read: the run recovers with
probability at least `exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)`, `E` the printed synthesis budget. -/
theorem success_probability_fault
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, zhRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF zhRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds zhRow_defs (F + 6) c zhRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst zhArtifact.gadgets aenv f₀ env zhArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) zhArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      zhArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds zhRow_defs (F + 6) (zeroCtx F c) (v "dim") zhRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (h5 : 5 ≤ v "ehL" + v "ehM") :
    Real.exp (-Λ) *
        (1 - FormalRV.Shor.EkeraHastad.Recover.ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") -
          1 / 2 ^ v "ehB" - (SExpr.evalF zhRow_defs (F + 6) (zeroCtx F c) recycledBound).re) ≤
      (eventProb zhRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) eventRec).re := by
  have h := success_probability_printed F env aenv c v T tb hv hargs hrecord hTT hTB hT hB
    hreq hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites
    hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl _ _ success_line
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL)
    (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT) ((0 : Nat) : ℂ)
  have hlook : ∀ s, s ∉ locNames → (zeroCtx F c).lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  rw [evalF_sub_any, Complex.sub_re] at h
  rw [row_defs, zhou_resource_definitions] at h ⊢
  rwa [recBound_value (F + 5) (zeroCtx F c) (v "ehM") (v "ehL") (v "ehA")
    (v "ehR0") (v "ehB") h5 (hlook _ (by decide)) (hlook _ (by decide)) (hlook _ (by decide))
    (hlook _ (by decide)) (hlook _ (by decide))] at h

/-- ★★ **The printed `shots` line of `Zhou2025.qppm`.**  If every run, whatever happened in the
runs before it, fails with probability at most `1 − exp(−Λ)·b`, `b` the printed bound, the
expected number of runs up to the first that recovers is at most `1 / (exp(−Λ)·b)`. -/
theorem expected_runs_printed (F : Nat) (c : Ctx) (Λ : ℝ) (b : SExpr)
    (_hb : zhNoise.shots = some b)
    (hpos : 0 < (SExpr.evalF zhRow_defs (F + 6) (zeroCtx F c) b).re) (fail : ℕ → ℝ)
    (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤
      1 - Real.exp (-Λ) * (SExpr.evalF zhRow_defs (F + 6) (zeroCtx F c) b).re) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤
        1 / (Real.exp (-Λ) * (SExpr.evalF zhRow_defs (F + 6) (zeroCtx F c) b).re) :=
  expected_runs_le Λ _ hpos fail h0 hfail

/-! ## The numbers at Table II -/

/-- ★ **The padding guard at Table II holds at `ehB = 7` for every modulus `N ≥ 2^2047`**: the
coset-index floor `⌈2^2060 / N⌉` is at most `2^13`. -/
theorem guard_at_point (N : Nat) (hN : 2 ^ 2047 ≤ N) :
    4 ^ (7 + 1) * (2 * 1010 * (22 * 544 + (2 ^ 2060 + N - 1) / N + 1)) ≤ 2 ^ 43 := by
  have hN0 : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos _) hN
  have hJ : (2 ^ 2060 + N - 1) / N ≤ 2 ^ 13 := by
    have : (2 ^ 2060 + N - 1) / N < 2 ^ 13 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hN0]
      have : 2 ^ 2060 ≤ 2 ^ 13 * N := by
        calc 2 ^ 2060 = 2 ^ 13 * 2 ^ 2047 := by rw [← pow_add]
          _ ≤ 2 ^ 13 * N := Nat.mul_le_mul_left _ hN
      omega
    omega
  calc 4 ^ (7 + 1) * (2 * 1010 * (22 * 544 + (2 ^ 2060 + N - 1) / N + 1))
      ≤ 4 ^ (7 + 1) * (2 * 1010 * (22 * 544 + 2 ^ 13 + 1)) := by gcongr
    _ ≤ 2 ^ 43 := by norm_num

/-- …and at the RSA-2048 witness `ehB = 8` fails it: the floor is `7402`. -/
theorem guard_fails_at_witness :
    ¬ 4 ^ (8 + 1) * (2 * 1010 * (22 * 544 +
        (2 ^ 2060 + FormalRV.Shor.Witness.RSA2048.N - 1) / FormalRV.Shor.Witness.RSA2048.N + 1)) ≤
      2 ^ 43 := by
  decide +kernel

set_option exponentiation.threshold 5000 in
/-- ★ **The exact part of the bound at the point**: `1 − ehTail(1003, 1023, 2^1030, 2^1006) − 2^{−7}`,
less `10^{−4}`, is at least `0.9879`. -/
theorem noiseless_at_point :
    (9879 / 10000 : ℝ) ≤ 1 - FormalRV.Shor.EkeraHastad.Recover.ehTail 1003 1023 (2 ^ 1030)
      (2 ^ 1006) - 1 / 2 ^ 7 - 1 / 10 ^ 4 := by
  simp only [FormalRV.Shor.EkeraHastad.Recover.ehTail]
  norm_num

/-- ★★ **The printed synthesis budget at Table II is at most `10^{−4}`**, with the context's
`synthEps` table the certified per-depth error. -/
theorem printed_budget_at_point (fuel : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, name ∉ locNames → c.lookupVar name = (v name : ℂ)) (Rq : ZhReq v)
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k) :
    (SExpr.evalF zhRow_defs fuel c recycledBound).re ≤ 1 / 10 ^ 4 := by
  have hnM : v "numMults" = 1010 := by rw [Rq.nM, Rq.nA, Rq.ehL, Rq.ehM, Rq.wExp]
  have hfit : ∀ m < v "numMults", m * v "wExp" ≤ v "ehL" + v "nA" := by
    intro m hm
    rw [hnM] at hm
    rw [Rq.wExp, Rq.nA, Rq.ehL, Rq.ehM]
    omega
  rw [recycledBound_value zhRow_defs fuel c (v "numMults") (v "wExp") (v "ehL") (v "nA")
    (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide))
    (by rw [Rq.nA, Rq.ehL, Rq.ehM]; norm_num) hfit]
  rw [show (fun k ↦ (c.lookupArr "synthEps" k).re) = ctDepthEps from funext hsynEq]
  refine (recycledWeight_le ctDepthEps _ (by positivity) ctDepthEps_prefix_le _ _ _ _).trans ?_
  rw [Rq.ehL, Rq.nA, Rq.ehL, Rq.ehM]
  norm_num

/-- The paper's per-CCZ target, `1.6·10⁻¹¹` (Sec. 3.6), charged to every CCZ and `|T>` state. -/
noncomputable def zhRateMagic : ℝ := 16 / 10 ^ 12

/-- The rate caps of the recorded run's locations. -/
noncomputable def zhCaps : List ℝ :=
  List.replicate (3907808077122805 + 8980017578638) geRateBlock ++
    List.replicate (6902206416 + 30279832) zhRateMagic ++
    List.replicate 6812096143 geRateL

theorem zh_caps_mem : ∀ c ∈ zhCaps, 0 ≤ c ∧ c < 1 := by
  intro c hc
  simp only [zhCaps, List.mem_append, List.mem_replicate] at hc
  rcases hc with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · unfold geRateBlock; norm_num
  · unfold zhRateMagic; norm_num
  · unfold geRateL; norm_num

/-- ★ **The budget of the recorded run's locations** is at most `4.03`. -/
theorem zh_budget : (zhCaps.map (fun q ↦ q / (1 - q))).sum ≤ 403 / 100 := by
  rw [zhCaps, List.map_append, List.map_append, List.sum_append, List.sum_append,
    budget_replicate, budget_replicate, budget_replicate]
  unfold geRateBlock zhRateMagic geRateL
  norm_num

/-- `exp(0.03) ≤ 1.0305`. -/
theorem exp_3_le : Real.exp (3 / 100) ≤ 10305 / 10000 := by
  have hb := Real.exp_bound (x := 3 / 100) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (n := 10) (by norm_num)
  have hb2 := (abs_le.mp hb).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb2
  linarith

/-- ★★ **The bound at the paper's rates**: `exp(−4.03) · s ≥ 0.0175` for a noiseless bound
`s ≥ 0.9879`. -/
theorem zh_value (s : ℝ) (hs : 9879 / 10000 ≤ s) :
    (175 : ℝ) / 10 ^ 4 ≤ Real.exp (-(403 / 100)) * s := by
  have hpos : 0 < Real.exp (403 / 100) := Real.exp_pos _
  have hE : Real.exp (403 / 100) ≤ 2.7182818286 ^ 4 * (10305 / 10000) := by
    have e : Real.exp (403 / 100) = Real.exp 1 ^ 4 * Real.exp (3 / 100) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    rw [e]
    have h4 : Real.exp 1 ^ 4 ≤ 2.7182818286 ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
    exact mul_le_mul h4 exp_3_le (Real.exp_pos _).le (by positivity)
  have hK : (175 : ℝ) / 10 ^ 4 ≤ 9879 / 10000 * (Real.exp (403 / 100))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc (175 : ℝ) / 10 ^ 4 * Real.exp (403 / 100)
        ≤ 175 / 10 ^ 4 * (2.7182818286 ^ 4 * (10305 / 10000)) :=
          mul_le_mul_of_nonneg_left hE (by norm_num)
      _ ≤ 9879 / 10000 := by norm_num
  rw [Real.exp_neg]
  calc (175 : ℝ) / 10 ^ 4 ≤ 9879 / 10000 * (Real.exp (403 / 100))⁻¹ := hK
    _ ≤ (Real.exp (403 / 100))⁻¹ * s := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpos.le)

/-- ★★★★★★★ **The success probability at Table II.**  At the paper
point of `zhou2025` (Table II, `ℓ = 1003`, `m = 1023`, `A = 2^1030`, `r₀ = 2^1006`, `ehB = 7`), with
the context's `synthEps` table the certified per-depth error, every realisation of the artifact
whose locations' fault budget is at most `4.03` (the listing of record at the paper's rates,
`zh_budget`) recovers the period's lattice pair with probability at least `0.0175` per run. -/
theorem success_at_point
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, zhRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF zhRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds zhRow_defs (F + 6) c zhRow.requires)
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst zhArtifact.gadgets aenv f₀ env zhArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (hA0 : v "ehA" = 2 ^ 1030) (hR0 : v "ehR0" = 2 ^ 1006) (hB0 : v "ehB" = 7)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) zhArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      zhArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 403 / 100)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds zhRow_defs (F + 6) (zeroCtx F c) (v "dim") zhRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ) :
    (175 : ℝ) / 10 ^ 4 ≤
      (eventProb zhRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) eventRec).re := by
  have hreq' := hreq
  rw [row_clauses.1, row_defs] at hreq'
  have Rq := zh_req_of_requires F c v hv hreq'
  have h5 : 5 ≤ v "ehL" + v "ehM" := by rw [Rq.ehL, Rq.ehM]; norm_num
  have hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re := fun k ↦ (hsynEq k).ge
  have h := success_probability_fault F env aenv c v T tb hv hargs hrecord hTT hTB hT hB hreq
    hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec N qs
    hN hlt _ hΛ ρ hvρ ha hcl h5
  -- the noiseless part at the point
  have hagree := withLoc_agree c 0 0 0 (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL)
    (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT) ((0 : Nat) : ℂ)
  have hlook : ∀ s, s ∉ locNames → (zeroCtx F c).lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  have harr : ∀ k, (zeroCtx F c).lookupArr "synthEps" k = c.lookupArr "synthEps" k := by
    intro k
    simp only [Ctx.lookupArr, zeroCtx, hagree.arrs]
  have hE := printed_budget_at_point (F + 6) (zeroCtx F c) v hlook Rq
    (fun k ↦ by rw [harr]; exact hsynEq k)
  rw [Rq.ehL, Rq.ehM, hA0, hR0, hB0] at h
  have hs : (9879 / 10000 : ℝ) ≤ 1 - FormalRV.Shor.EkeraHastad.Recover.ehTail 1003 1023 (2 ^ 1030)
      (2 ^ 1006) - 1 / 2 ^ 7 - (SExpr.evalF zhRow_defs (F + 6) (zeroCtx F c) recycledBound).re := by
    linarith [noiseless_at_point]
  exact (zh_value _ hs).trans h

#verify_clean fault_clauses
#verify_clean source_holds
#verify_clean artifact_meets_row
#verify_clean success_probability_printed
#verify_clean success_probability_fault
#verify_clean expected_runs_printed
#verify_clean guard_at_point
#verify_clean guard_fails_at_witness
#verify_clean noiseless_at_point
#verify_clean printed_budget_at_point
#verify_clean zh_caps_mem
#verify_clean zh_budget
#verify_clean exp_3_le
#verify_clean zh_value
#verify_clean success_at_point

end FormalRV.Audit.Zhou2025.Compilation
