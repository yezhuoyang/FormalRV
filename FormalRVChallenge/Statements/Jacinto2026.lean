import FormalRV.Audit.Jacinto2026.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Jacinto2026.Resource.Logical.ToffoliCount

/-!
# Jacinto et al. 2026: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/Jacinto2026.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.Jacinto2026`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.Jacinto2026

section

open FormalRV.Audit.Jacinto2026.Compilation FormalRV.Audit.Jacinto2026 FormalRV.Audit
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open FormalRV.Audit.Jacinto2026.Semantic (jcDefs jcTop)
open FormalRV.Audit.Jacinto2026.Driver (JcReq jc_req_of_requires jacinto_resource_definitions
  source_outcomes)
open FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent (recBound recBound_value)
open FormalRV.Audit.ReadBaseEvent (eventRec eventWidth_value)

/-- **`Jacinto2026.qppm` meets its own printed `spec program:` row on a machine with
located logical errors**, as parsed from the file, from the row's premises alone.

At every parameter point meeting the row's parsed `requires`, with the context's and the program's
tables agreeing (`T`, `KC`, `KCbar`), the context's `synthEps` table at least the certified error of
a request of each depth (`ctDepthEps`), its `synthBits` and `tSynth` tables at least the Clifford+T
policy's steps of each depth (`ctDepthL`, `ctDepthT`), and the row read at a fuel at which the
program instantiates, whenever the artifact's footprint fits the machine: the ideal program
denotes a channel, and for all rates `pL, pT, pI ≥ 0`, every idle bound `V` and every located
realisation `N` of the program with at most `V` idle locations, the row holds of `N` in the row's
context with the noise specification's names bound
(`ensures … within ||Tr_anc(.)||_1 <= E + 2·L`,
`outcomes Pr[ ehRecoverable(…) ] ≥ (1 - ehTail(…) - 1/2^ehB) - E - L`). -/
theorem artifact_meets_printed_spec
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcRow_defs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcRow_defs (F + 6) c jcRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst jcArtifact.gadgets aenv f₀ env jcArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (v "dim"),
      groundDenote (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        jcArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (v "dim") → Square (v "dim")),
      LocatedGround rs (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        jcArtifact.prog N V →
      NoisyRow jcRow jcRow_defs (F + 6)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nL)
          (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nT) (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) jcRow_traceNormError N := sorry

end

section

open FormalRV.Audit.Jacinto2026.Compilation FormalRV.Audit.Jacinto2026 FormalRV.Audit
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.Jacinto2026.Semantic (jcDefs jcTop)
open FormalRV.Audit.Jacinto2026.Driver (JcReq jc_req_of_requires jacinto_resource_definitions
  source_outcomes)
open FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent (recBound recBound_value)
open FormalRV.Audit.ReadBaseEvent (eventRec)

/-- **The success probability at the monolithic point.**  At the paper point of
`jacinto2026` (`ℓ = 1003`, `m = 1023`, `A = 2^1030`, `r₀ = 2^1006`, `ehB = 3`), with the context's
`synthEps` table the certified per-depth error, every realisation of the artifact whose
locations' fault budget is at most `0.6316` (the listing of record at the paper's rates,
`jc_budget`) recovers the period's lattice pair with probability at least `0.4625` per run. -/
theorem success_at_point
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcRow_defs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcRow_defs (F + 6) c jcRow.requires)
    (hsynEq : ∀ k, (c.lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst jcArtifact.gadgets aenv f₀ env jcArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (hA0 : v "ehA" = 2 ^ 1030) (hR0 : v "ehR0" = 2 ^ 1006) (hB0 : v "ehB" = 3)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      jcArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 6316 / 10000)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds jcRow_defs (F + 6) (zeroCtx F c) (v "dim") jcRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ) :
    (4625 : ℝ) / 10 ^ 4 ≤
      (eventProb jcRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ) eventRec).re := sorry

end

section

open FormalRV.Audit.Jacinto2026.ResourceCount FormalRV.Audit.Jacinto2026 FormalRV.Audit
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open FormalRV.QParamSpec.BasisCostAlgebra
  (cost_seq cost_add_eq cost_unrollAsc_const cost_unrollAsc_sum)
open FormalRV.Audit.Jacinto2026.Semantic
variable {aenv : ArrEnv}

/-- The elaborated parsed program at the monolithic point prices with that Toffoli field. -/
theorem jacinto_toffoli_monolithic (v : String → Nat) (hv : MonolithicPoint v) (F : Nat)
    (hF : 200 ≤ F) (env lenv : VarEnv) (hg : Globals env aenv v) :
    ∃ c : Cost, (elabAt jcGadgets aenv F env jcProgram).costN? 0 lenv aenv = some c
      ∧ c.toff = 1591270802 := sorry

end

end FormalRV.Headline.Jacinto2026
