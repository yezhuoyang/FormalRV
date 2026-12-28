import FormalRV.Audit.CainXuFixedSmallerCode.Semantic.Compilation.StochasticSuccess

/-!
# Cain, Xu et al. 2026, repaired program on the smaller code: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/CainXuFixedSmallerCode.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.CainXuFixedSmallerCode`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.CainXuFixedSmallerCode

section

open FormalRV.Audit.CainXuFixedSmallerCode.Compilation FormalRV.Audit.CainXuFixedSmallerCode FormalRV.Audit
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
        GidneyEkera2021.HoareReadoutEvent.eventRec).re := sorry

end

end FormalRV.Headline.CainXuFixedSmallerCode
