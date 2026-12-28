import FormalRV.Audit.Gidney2025.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointMultiRun

/-!
# Gidney 2025: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/Gidney2025.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.Gidney2025`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.Gidney2025

section

open FormalRV.Audit.Gidney2025.Compilation FormalRV.Audit.Gidney2025 FormalRV.Audit
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed

/-- **`Gidney2025.qppm` meets its own printed `spec program:` row on a machine with
located logical errors**, as parsed from the file, at every parameter point meeting the parsed
`requires`, under the paper's Assumption 2.

The context's `synthEps` table is at least the certified error of a request of each depth
(`ctDepthEps`), its `synthBits` and `tSynth` tables at least the Clifford+T policy's steps of each
depth (`ctDepthL`, `ctDepthT`), and the row is read at a fuel at which the program instantiates.
The machine's data region covers the record register (`recTop ≤ D`).  Whenever the artifact's
footprint fits the machine:

* the ideal program denotes a channel;
* for all rates `pL, pT, pI ≥ 0`, every idle bound `V` and every located realisation `N` of the
  program with at most `V` idle locations on a machine meeting the file's `noise` specification
  (`LocatedGround`), the row holds of `N` in the row's context with `pL`, `pT`, `pI`, the
  program's step counts `N_L`, `N_T` and `N_I = V` bound as the noise specification defines them.

No trace preservation is assumed of `N`: it follows from the model (`artifact_checked`). -/
theorem artifact_meets_printed_spec
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hreq : SProp'.holds g25Row_defs (topFuel F u) c g25Row.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst g25Artifact.gadgets aenv f₀ env g25Artifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (u "dim"),
      groundDenote (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
        g25Artifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (u "dim") → Square (u "dim")),
      LocatedGround rs (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
        g25Artifact.prog N V →
      NoisyRow g25Row g25Row_defs (topFuel F u)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nL)
          (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nT) (V : ℂ))
        (u "dim") D (pool ma mb (mb + r)) g25Row_traceNormError N := sorry

end

section

open FormalRV.Audit.Gidney2025.PaperPointMultiRun FormalRV.Audit.Gidney2025 FormalRV.Audit
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.Audit.Gidney2025.PaperPointEndToEnd
open FormalRV.Audit.Gidney2025.PaperPointTables (TR pctx tables_at tbarR params pa_Tbar)
open Classical
open FormalRV.Shor.EkeraHastad.Recover (ehTail)
open FormalRV.Shor.EkeraHastad.MultiRun (Compatible recoverAny recoverAny_factors keepBound)
open FormalRV.Shor.RepeatedRuns (negBin negBin_mean_le)

/-- **A run of `Gidney2025.qppm` at the paper point, under independent stochastic faults, gives a
useful sample.** Every realisation `N` of the artifact with stochastic faults at rates `qs` below
one and budget `Σ q/(1 − q) ≤ Λ` meets the useful event (argument below `2^1034`) with probability
at least `exp(−Λ)·(0.9252 − 2·10⁻⁹·32)`, from every admitted input, under the paper's Assumption 2
for the event. -/
theorem paper_point_success_fault (hA2 : Assumption2On (recEv usefulA 1 uP) uP)
    (D Bmax Rmax ab mb ma n : Nat) (hdata : uP "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uP "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenvP
      (admitCallB g25SourceGadgets D aenvP (synthOKB D aenvP) n) (synthOKB D aenvP) params 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP ab mb ma params
      g25Artifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uP "dim") → Square (uP "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvP) g25Artifact.gadgets f F' aenvP (uP "dim") ab mb ma params
      g25Artifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uP "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uP) pctx (uP "dim") trow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uP "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (9252 / 10000 - 2 / 10 ^ 9 * 32) ≤
      (eventProb gDefs (topFuel 0 uP) pctx (uP "dim") (N ρ) (recPred usefulA 1)).re := sorry

end

end FormalRV.Headline.Gidney2025
