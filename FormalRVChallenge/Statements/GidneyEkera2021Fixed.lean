import FormalRV.Audit.GidneyEkera2021Fixed.Semantic.Compilation.StochasticSuccess

/-!
# Gidney and Ekerå 2021, repaired program: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/GidneyEkera2021Fixed.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.GidneyEkera2021Fixed`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.GidneyEkera2021Fixed

section

open FormalRV.Audit.GidneyEkera2021Fixed.Compilation FormalRV.Audit.GidneyEkera2021Fixed FormalRV.Audit
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.GidneyEkera2021.Compilation (zeroCtx success_probability_fault readBound
  row_clauses)

/-- **The success probability at the GidneyEkera2021Fixed point.**  At GE2021's Ekerå–Håstad numbers
(`ℓ = 1003`, `m = 1023`, `A = 2^1030`, `r₀ = 2^1006`) with `ehB = 8`, and the context's `synthEps`
table the certified per-depth error, every realisation of `GE2021Fixed.qppm` whose locations' fault
budget is at most `0.050992` (`fx_budget`: the System row at the rates above) recovers the period's
lattice pair with probability at least `0.9423` per run. -/
theorem success_at_point
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, fxRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF fxRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds fxRow_defs (F + 6) c fxRow.requires)
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst fxArtifact.gadgets aenv f₀ env fxArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (hL : v "ehL" = 1003) (hM' : v "ehM" = 1023)
    (hA0 : v "ehA" = 2 ^ 1030) (hR0 : v "ehR0" = 2 ^ 1006) (hB0 : v "ehB" = 8)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) fxArtifact.gadgets f F' aenv ab mb ma env
      fxArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) fxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      fxArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 50992 / 1000000)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds fxRow_defs (F + 6) (zeroCtx F c) (v "dim") fxRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ) :
    (9423 : ℝ) / 10 ^ 4 ≤
      (eventProb fxRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ)
        FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent.eventRec).re := sorry

end

end FormalRV.Headline.GidneyEkera2021Fixed
