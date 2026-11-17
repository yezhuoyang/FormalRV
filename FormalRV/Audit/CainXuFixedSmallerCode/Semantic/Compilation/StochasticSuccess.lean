import FormalRV.Audit.CainXuFixedSmallerCode.Semantic.Compilation.ArtifactIsCainXu
import FormalRV.Audit.CainXu2026.Semantic.Compilation.StochasticSuccess

/-!
# `CainXuFixedSmallerCode.qppm` under independent stochastic faults, at an extrapolated rate

The logical stage of the study is CainXu2026's (`artifact_eq`), so the baseline's bound holds for it:
every realisation of the artifact whose locations' budget `Σ q/(1 − q)` is at most `Λ` recovers with
probability at least `exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)`
(`FormalRV.Audit.CainXu2026.Compilation.success_probability_fault`). What differs is the budget: the
code is the `[[468, 36, 20]]` canonical lifted-product code, and a run is the windowed listing of
`Resource/Surgery/README.md`, `50,528,818,244,291,000 ns` = 584.8 days.

No block error rate of that code is published or simulated. Its rate here is **extrapolated**: Cain
et al. fit the block error per cycle of their own lifted-product code of distance 20
(`lp^{3,5}_20`, `[[1122, 148, ≤ 20]]`) by `10^{18.5}·p^{10}`, the exponent `d/2`. At `p = 10⁻³` that
is `10^{−11.5}`, charged here as `3.17·10⁻¹²` per block and cycle (`rate_block_law`), not scaled down
for the smaller block. A logical measurement or `|Y+>` preparation is one code surgery, `14` cycles at
that rate (`rate_L_law`). The states' rates are the paper's. The rates are stated inputs, as the
baseline's are.

At these rates the budget of the windowed run's locations is `754.70` (`sc_budget`,
`sc_budget_ge`), so the bound is `exp(−754.71) · 0.9897`, about `10⁻³²⁸`: no useful statement. The
logical measurements carry `444.7` of it, the `1,608` idle blocks `257.6`, the `|T>` states `51.2`,
the CCZ states `1.2`. The states' `52.4` does not depend on the code (`states_budget_ge`): whatever the
block's rate, the bound stays below `exp(−52.4)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXuFixedSmallerCode.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.CainXu2026.Compilation (cxRow cxRow_defs zeroCtx readBound
  success_probability_fault cxRateCCZ cxRateT)

/-! ## The rates -/

/-- One block-round of the `[[468, 36, 20]]` block, extrapolated. -/
noncomputable def scRateBlock : ℝ := 317 / 10 ^ 14

/-- Cain et al.'s fit for their distance-20 lifted-product code, `10^{18.5}·p^{10}` at `p = 10⁻³`,
is at most the charged rate, which exceeds it by less than `0.3%`. -/
theorem rate_block_law :
    10 ^ 18 * Real.sqrt 10 * (1 / 1000 : ℝ) ^ 10 ≤ scRateBlock ∧
      scRateBlock ≤ 1003 / 1000 * (10 ^ 18 * Real.sqrt 10 * (1 / 1000 : ℝ) ^ 10) := by
  have hlo : Real.sqrt ((3162 / 1000) ^ 2) ≤ Real.sqrt 10 := Real.sqrt_le_sqrt (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at hlo
  have hhi : Real.sqrt 10 ≤ Real.sqrt ((317 / 100) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at hhi
  unfold scRateBlock
  constructor <;> nlinarith

/-- One logical measurement or `|Y+>` preparation: one code surgery's `14` cycles. -/
noncomputable def scRateL : ℝ := 4438 / 10 ^ 14

theorem rate_L_law : scRateL = 14 * scRateBlock := by
  unfold scRateL scRateBlock; norm_num

/-! ## Λ of the windowed run

The locations are the `.qppm`'s, as `compiler/analysis/system_sensitivity/shot_count.ml` reads them
(`export_hierarchy.exe --expected-attempts`, stored in
`Resource/Reports/HierarchicalRuntime/CainXuFixedSmallerCode.expected_attempts.json`): the printed
`10,019,993,748,560` logical measurements and `|Y+>` preparations, `11,078,678,128` CCZ states and
`25,606,545` `|T>` states, and the idle locations of the `1,608` blocks of the register for the
windowed run, `81,250,339,736,820` block-rounds of the paper's `1 ms` cycle. -/

/-- The rate caps of the windowed run's locations. -/
noncomputable def scCaps : List ℝ :=
  capsOf [(81250339736820, scRateBlock), (11078678128, cxRateCCZ), (25606545, cxRateT),
    (10019993748560, scRateL)]

/-- Every rate cap of the windowed run's locations lies in `[0, 1)`. -/
theorem sc_caps_mem : ∀ c ∈ scCaps, 0 ≤ c ∧ c < 1 :=
  capsOf_mem (by norm_num [scRateBlock, cxRateCCZ, cxRateT, scRateL])

/-- **The budget of the windowed run's locations** is at most `754.71`. -/
theorem sc_budget : (scCaps.map (fun q ↦ q / (1 - q))).sum ≤ 75471 / 100 := by
  rw [scCaps, capsOf_budget]; norm_num [scRateBlock, cxRateCCZ, cxRateT, scRateL]

/-- The budget is at least `754.70`: the bound of this form is no better than `exp(−754.70)`. -/
theorem sc_budget_ge : 75470 / 100 ≤ (scCaps.map (fun q ↦ q / (1 - q))).sum := by
  rw [scCaps, capsOf_budget]; norm_num [scRateBlock, cxRateCCZ, cxRateT, scRateL]

/-- The states alone, at the paper's rates, carry at least `52.4` of the budget, whatever the code. -/
theorem states_budget_ge :
    524 / 10 ≤ ((capsOf [(11078678128, cxRateCCZ), (25606545, cxRateT)]).map
      (fun q ↦ q / (1 - q))).sum := by
  rw [capsOf_budget]; norm_num [cxRateCCZ, cxRateT]

/-- **`CainXuFixedSmallerCode.qppm` under independent stochastic faults of the windowed run's
budget.**  Under the hypotheses of the baseline's `success_probability_fault`, every realisation `N`
of the artifact with stochastic faults at rates `qs` below one and budget at most `754.71`
(`sc_budget`: the windowed run at the rates above) recovers with probability at least
`exp(−754.71) · (1 − ehTail − 2^{−ehB} − E)`, `E` the printed synthesis budget, from every admitted
input.  The row is the artifact's printed `program` row, CainXu2026's. -/
theorem success_at_windows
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
    (hfuel : ∃ f₀ G₀, inst scArtifact.gadgets aenv f₀ env scArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrlWire" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) scArtifact.gadgets f F' aenv ab mb ma env
      scArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) scArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      scArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 75471 / 100)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds cxRow_defs (F + 6) (zeroCtx F c) (v "dim") cxRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (h5 : 5 ≤ v "ehL" + v "ehM") :
    Real.exp (-(75471 / 100)) *
        (1 - FormalRV.Shor.EkeraHastad.Recover.ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") -
          1 / 2 ^ v "ehB" - (SExpr.evalF cxRow_defs (F + 6) (zeroCtx F c) readBound).re) ≤
      (eventProb cxRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ)
        GidneyEkera2021.HoareReadoutEvent.eventRec).re := by
  rw [artifact_eq] at hfuel hfit hN
  exact success_probability_fault F env venv aenv c v T tb hv hargs hrecord hTT hTB hT hB hreq
    hsyn hwL hwT hfuel D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec N qs
    hN hlt _ hΛ ρ hvρ ha hcl h5

#verify_clean rate_block_law
#verify_clean rate_L_law
#verify_clean sc_caps_mem
#verify_clean sc_budget
#verify_clean sc_budget_ge
#verify_clean states_budget_ge
#verify_clean success_at_windows

end FormalRV.Audit.CainXuFixedSmallerCode.Compilation
