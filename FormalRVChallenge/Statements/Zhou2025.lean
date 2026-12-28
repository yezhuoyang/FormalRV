import FormalRV.Audit.Zhou2025.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Zhou2025.Resource.Logical.ToffoliCount

/-!
# Zhou et al. 2025: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/Zhou2025.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.Zhou2025`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.Zhou2025

section

open FormalRV.Audit.Zhou2025.Compilation FormalRV.Audit.Zhou2025 FormalRV.Audit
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

/-- **`Zhou2025.qppm` meets its own printed `spec program:` row on a machine with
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
      NoisyRow zhRow zhRow_defs (F + 6)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL)
          (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT) (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) zhRow_traceNormError N := sorry

end

section

open FormalRV.Audit.Zhou2025.Compilation FormalRV.Audit.Zhou2025 FormalRV.Audit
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

/-- **The success probability at Table II.**  At the paper
point of `zhou2025` (Table II, `ℓ = 1003`, `m = 1023`, `A = 2^1030`, `r₀ = 2^1006`, `ehB = 7`), with
the context's `synthEps` table the certified per-depth error, every realisation of the artifact
whose locations' fault budget is at most `6.83` (the listing of record at the paper's rates,
`zh_budget`) recovers the period's lattice pair with probability at least `0.0010` per run. -/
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
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 683 / 100)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds zhRow_defs (F + 6) (zeroCtx F c) (v "dim") zhRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ) :
    (10 : ℝ) / 10 ^ 4 ≤
      (eventProb zhRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) eventRec).re := sorry

end

section

open FormalRV.Audit.Zhou2025.ResourceCount FormalRV.Audit.Zhou2025 FormalRV.Audit
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.Zhou2025.Driver (zWidth)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (hadamardsCost toffLookupAddN cosetPrepLowCost)
open GERunway
open FormalRV.Audit.Zhou2025.Semantic
open CxGenvCongr (callNames)

/-- **At Table II's point the parsed source has 6,902,206,416 Toffolis**, against the paper's
stated `3 × 10⁹` CCZ (Sec. 3.6): in any environment whose names read Table II's values, the
elaborated call `zhRecycled(cb)` of the parsed file prices, and its Toffoli field is that number. -/
theorem zhou_toffoli_at_table_two (f : Nat) (env lenv : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (tT : Nat → Nat) (cbE : GExpr)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT)) (hv : TableTwo v) :
    ∃ c : Cost, (elabAt zhGadgets aenv (f + 81) env
        (Circ.call "zhRecycled" [cbE] (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv = some c
      ∧ c.toff = 6902206416 := sorry

end

end FormalRV.Headline.Zhou2025
