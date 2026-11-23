import FormalRV.Audit.AliceBob.Semantic.Compilation.CatPrintedSuccess
import FormalRV.Audit.AliceBob.Semantic.Validation.PointFault

/-!
# `AliceBobCat.qppm` under independent stochastic faults at the paper's RSA-2048 point

This module is `Validation/PointFault` for the cat-form stages `AliceBobCat.qppm` and
`AliceBobLdpcCat.qppm`, from which both chips' encoded stages are lowered: the printed `success`
line of the cat stage (`Compilation/CatPrintedSuccess`) at the point of `PointTables`, with the
budgets of the cat stage's locations (`Compilation/StochasticSuccess`).

* `cat_point_success_fault`: every realisation of the cat artifact with stochastic faults of budget
  `Σ q/(1 − q) ≤ Λ` gives the Ekerå–Håstad good pair with probability at least
  `exp(−Λ)·(1/8 − 2·10⁻⁹·25)`, from every admitted input, under the paper's Assumption 2
  (`cat_success_probability_requests`); `cat_success_at_point`: at least `0.1038` a run when the
  budget is at most `0.1851` (`cat_budget`).
* `cat_point_printed_budget`, `cat_point_success_printed`, `cat_printed_success_at_point`: the
  printed `success` line at the point, read in the cat stage's zero-rate context over `pctxS`.
* For the LDPC-cat chip, whose cat stage holds the gadgets, the program, the row and the noise
  block of `AliceBobCat.qppm` (`Compilation/CatStage`): `ldpc_cat_point_success_fault`,
  `ldpc_cat_success_at_point` (budget at most `1.7059`, `ldpc_cat_budget`: at least `0.0227` a
  run), `ldpc_cat_success_at_point_rounds` (budget at most `1.0804`, `ldpc_cat_budget_rounds`: at
  least `0.0424`), `ldpc_cat_point_success_printed`, `ldpc_cat_printed_success_at_point`.

The expected numbers of runs follow from these per-run bounds by `expected_runs_at_point` (a run
of probability at least `0.1038`: at most `9.64` runs), `ldpc_expected_runs_at_point` (`0.0227`:
at most `44.06`) and `ldpc_expected_runs_at_point_rounds` (`0.0424`: at most `23.59`), which are
statements about any runs with those probabilities. The hypotheses left are those of
`Validation/PointFault`: Assumption 2, the layout, the fit of the footprint, the realisation with
its fault rates and the admitted input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Semantic.Validation

open FormalRV.Audit.Gidney2025
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation (gradBound)
open FormalRV.Audit.AliceBob.Compilation
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow)

/-! ## A run of the cat stage at the point -/

/-- **A run of `AliceBobCat.qppm` at the point, under independent stochastic faults.**  Every
realisation `N` of the cat artifact with stochastic faults at rates `qs` below one and budget
`Σ q/(1 − q) ≤ Λ` gives the Ekerå–Håstad good pair with probability at least
`exp(−Λ)·(1/8 − 2·10⁻⁹·25)`, from every admitted input, under the paper's Assumption 2. -/
theorem cat_point_success_fault (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) catArtifact.gadgets f F' aenvS ab mb ma params
      catArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) catArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      catArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 2 / 10 ^ 9 * 25) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re := by
  have h := cat_success_probability_requests 0 pctx TR uS aenvS params tbarR pctx_values
    pctx_recBase pctx_Tanf pctx_Tbar pctx_tables pctx_Pmod pctx_Pm1 aenvS_Tbar params_values
    (point_requires_at_top_fuel 0) hA2 point_margin D Bmax Rmax ab mb ma hdata hD hA' hR hM
    f F' sites r hfit hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl
  rwa [uS_gradBits] at h

/-- **The success probability of the cat-form stage at the paper's point.**  Under the paper's
Assumption 2, every realisation of the cat artifact whose locations' fault budget is at most
`0.1851` (`cat_budget`: the locations of a run of the cat stage at the paper's rates) gives the
Ekerå–Håstad good pair with probability at least `0.1038` per run, from every admitted input. -/
theorem cat_success_at_point (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) catArtifact.gadgets f F' aenvS ab mb ma params
      catArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) catArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      catArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 1851 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (1038 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re :=
  (ab_value _ (by norm_num)).trans (cat_point_success_fault hA2 D Bmax Rmax ab mb ma hdata hD hA'
    hR hM f F' sites r hfit hsites hrec N qs hN hlt _ hΛ ρ hvρ ha hcl)

/-! ## The printed `success` line of the cat stage at the point -/

/-- **The printed synthesis budget at the point** is at most `25·10⁻⁹`, read in the cat stage's
zero-rate context over `pctxS`, in any definition table and at any fuel. -/
theorem cat_point_printed_budget (de : DefEnv) (fuel F : Nat) :
    (SExpr.evalF de fuel (catZeroCtx F uS pctxS) gradBound).re ≤ 25 / 10 ^ 9 := by
  have hagree := withLoc_agree pctxS 0 0 0
    (SExpr.evalF catNoise.defs (topFuel F uS) pctxS catNoise.nL)
    (SExpr.evalF catNoise.defs (topFuel F uS) pctxS catNoise.nT) ((0 : Nat) : ℂ)
  have hg : (catZeroCtx F uS pctxS).lookupVar "gradBits" = ((25 : ℕ) : ℂ) := by
    rw [show (catZeroCtx F uS pctxS).lookupVar "gradBits" = pctxS.lookupVar "gradBits" from
      hagree.vars "gradBits" (by decide), pctxS_values, uS_gradBits]
  have hsyn : ∀ k, ((catZeroCtx F uS pctxS).lookupArr "synthEps" k).re ≤ ctDepthEps k := by
    intro k
    rw [show (catZeroCtx F uS pctxS).lookupArr "synthEps" k = pctxS.lookupArr "synthEps" k from
      rfl, pctxS_synthEps, Complex.ofReal_re]
  have h := (gradBound_le de fuel (catZeroCtx F uS pctxS) 25 hg ctDepthEps hsyn).trans
    (depth_sum_le 25 (by norm_num))
  exact h.trans (le_of_eq (by norm_num))

/-- **The printed `success` line of `AliceBobCat.qppm` at the point.**  For a fitted footprint
instantiated at fuel `f`, read at any row fuel covering it, every realisation `N` of the cat
artifact with stochastic faults at rates `qs` below one and budget `Σ q/(1 − q) ≤ Λ` meets the event
of the printed line with probability at least `exp(−Λ)·(1/8 − 25·10⁻⁹)`, from every admitted input,
under the paper's Assumption 2. The printed synthesis tables are `pctxS`'s. -/
theorem cat_point_success_printed (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) catArtifact.gadgets f F' aenvS ab mb ma params
      catArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (F : Nat) (hF : f ≤ topFuel F uS)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) catArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      catArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds catRow_defs (topFuel F uS) (catZeroCtx F uS pctxS) (uS "dim")
      catRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 25 / 10 ^ 9) ≤
      (eventProb catRow_defs (topFuel F uS) (catZeroCtx F uS pctxS) (uS "dim") (N ρ)
        tPred).re := by
  obtain ⟨Gp, -, -, -, -, -, -, -, hi, -⟩ := groundFit_some hfit
  have hreq : SProp'.holds catRow_defs (topFuel F uS) pctxS catRow.requires := by
    rw [cat_row_defs, cat_row]; exact point_printed_requires F
  have h := cat_success_probability_fault F pctxS TR uS aenvS params tbarR pctxS_values
    pctxS_recBase
    (fun n ↦ by rw [pctxS_arr "Tanf" (by decide)]; exact pctx_Tanf n)
    (fun n ↦ by rw [pctxS_arr "Tbar" (by decide)]; exact pctx_Tbar n) pctxS_tables
    (fun n ↦ by rw [pctxS_arr "Pmod" (by decide)]; exact pctx_Pmod n)
    (fun n ↦ by rw [pctxS_arr "Pm1" (by decide)]; exact pctx_Pm1 n) aenvS_Tbar params_values
    hreq hA2 point_margin
    (fun k ↦ by rw [pctxS_synthEps, Complex.ofReal_re])
    (fun d ↦ by rw [pctxS_synthBits, Complex.natCast_re])
    (fun d ↦ by rw [pctxS_tSynth, Complex.natCast_re])
    ⟨f, Gp, hi, hF⟩ D Bmax Rmax ab mb ma hdata hD hA' hR hM f F' sites r hfit hsites hrec N qs hN
    hlt Λ hΛ ρ hvρ ha hcl
  have hE := cat_point_printed_budget catRow_defs (topFuel F uS) F
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) h
  linarith

/-- **The printed `success` line of the cat stage at the point, in numbers.**  When the budget is
at most `0.1851` (`cat_budget`), the event of the printed line has probability at least `0.1038`
per run. -/
theorem cat_printed_success_at_point (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) catArtifact.gadgets f F' aenvS ab mb ma params
      catArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (F : Nat) (hF : f ≤ topFuel F uS)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) catArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      catArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 1851 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds catRow_defs (topFuel F uS) (catZeroCtx F uS pctxS) (uS "dim")
      catRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (1038 / 10 ^ 4 : ℝ) ≤
      (eventProb catRow_defs (topFuel F uS) (catZeroCtx F uS pctxS) (uS "dim") (N ρ)
        tPred).re :=
  (ab_value _ (by norm_num)).trans (cat_point_success_printed hA2 D Bmax Rmax ab mb ma hdata hD
    hA' hR hM f F' sites r hfit hsites hrec F hF N qs hN hlt _ hΛ ρ hvρ ha hcl)

/-! ## The LDPC-cat chip's cat stage -/

/-- **A run of `AliceBobLdpcCat.qppm` at the point, under independent stochastic faults**:
`cat_point_success_fault` for the LDPC-cat chip's cat stage, whose gadgets and program body are
`AliceBobCat.qppm`'s. -/
theorem ldpc_cat_point_success_fault (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS ab mb ma params
      ldpcCatArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS (uS "dim") ab mb ma
      params ldpcCatArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 2 / 10 ^ 9 * 25) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re := by
  rw [ldpc_cat_artifact_gadgets, ldpc_cat_artifact_program] at hfit hN
  exact cat_point_success_fault hA2 D Bmax Rmax ab mb ma hdata hD hA' hR hM f F' sites r hfit
    hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl

/-- **The success probability of the LDPC-cat chip's cat stage at the paper's point.**  Under the
paper's Assumption 2, every realisation of the artifact whose locations' fault budget is at most
`1.7059` (`ldpc_cat_budget`: a cycle of every block in each microsecond of the chip's listing)
gives the Ekerå–Håstad good pair with probability at least `0.0227` per run, from every admitted
input. -/
theorem ldpc_cat_success_at_point (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS ab mb ma params
      ldpcCatArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS (uS "dim") ab mb ma
      params ldpcCatArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 17059 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (227 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re :=
  (ldpc_cat_value _ (by norm_num)).trans (ldpc_cat_point_success_fault hA2 D Bmax Rmax ab mb ma
    hdata hD hA' hR hM f F' sites r hfit hsites hrec N qs hN hlt _ hΛ ρ hvρ ha hcl)

/-- **The success probability of the LDPC-cat chip's cat stage by the rounds its listing runs.**
When the budget is at most `1.0804` (`ldpc_cat_budget_rounds`), the good pair has probability at
least `0.0424` per run. -/
theorem ldpc_cat_success_at_point_rounds (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS ab mb ma params
      ldpcCatArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS (uS "dim") ab mb ma
      params ldpcCatArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 10804 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (424 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re :=
  (ldpc_cat_value_rounds _ (by norm_num)).trans (ldpc_cat_point_success_fault hA2 D Bmax Rmax ab
    mb ma hdata hD hA' hR hM f F' sites r hfit hsites hrec N qs hN hlt _ hΛ ρ hvρ ha hcl)

/-- **The printed `success` line of `AliceBobLdpcCat.qppm` at the point**:
`cat_point_success_printed` for the artifact, the row and the `define` table read from the LDPC-cat
chip's cat stage. -/
theorem ldpc_cat_point_success_printed (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS ab mb ma params
      ldpcCatArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (F : Nat) (hF : f ≤ topFuel F uS)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS (uS "dim") ab mb ma
      params ldpcCatArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds ldpcCatRow_defs (topFuel F uS) (catZeroCtx F uS pctxS) (uS "dim")
      ldpcCatRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 25 / 10 ^ 9) ≤
      (eventProb ldpcCatRow_defs (topFuel F uS) (catZeroCtx F uS pctxS) (uS "dim") (N ρ)
        tPred).re := by
  rw [ldpc_cat_artifact_gadgets, ldpc_cat_artifact_program] at hfit hN
  rw [ldpc_cat_row_defs, ldpc_cat_row] at ha
  rw [ldpc_cat_row_defs]
  exact cat_point_success_printed hA2 D Bmax Rmax ab mb ma hdata hD hA' hR hM f F' sites r hfit
    hsites hrec F hF N qs hN hlt Λ hΛ ρ hvρ ha hcl

/-- **The printed `success` line of the LDPC-cat chip's cat stage at the point, in numbers.**
When the budget is at most `1.7059` (`ldpc_cat_budget`), the event of the printed line has
probability at least `0.0227` per run. -/
theorem ldpc_cat_printed_success_at_point (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS ab mb ma params
      ldpcCatArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (F : Nat) (hF : f ≤ topFuel F uS)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcCatArtifact.gadgets f F' aenvS (uS "dim") ab mb ma
      params ldpcCatArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 17059 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds ldpcCatRow_defs (topFuel F uS) (catZeroCtx F uS pctxS) (uS "dim")
      ldpcCatRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (227 / 10 ^ 4 : ℝ) ≤
      (eventProb ldpcCatRow_defs (topFuel F uS) (catZeroCtx F uS pctxS) (uS "dim") (N ρ)
        tPred).re :=
  (ldpc_cat_value _ (by norm_num)).trans (ldpc_cat_point_success_printed hA2 D Bmax Rmax ab mb ma
    hdata hD hA' hR hM f F' sites r hfit hsites hrec F hF N qs hN hlt _ hΛ ρ hvρ ha hcl)

#verify_clean cat_point_success_fault
#verify_clean cat_success_at_point
#verify_clean cat_point_printed_budget
#verify_clean cat_point_success_printed
#verify_clean cat_printed_success_at_point
#verify_clean ldpc_cat_point_success_fault
#verify_clean ldpc_cat_success_at_point
#verify_clean ldpc_cat_success_at_point_rounds
#verify_clean ldpc_cat_point_success_printed
#verify_clean ldpc_cat_printed_success_at_point

end FormalRV.Audit.AliceBob.Semantic.Validation
