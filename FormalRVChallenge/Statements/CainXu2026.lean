import FormalRV.Audit.CainXu2026.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.CainXu2026.Semantic.Compilation.StochasticSuccess

/-!
# Cain, Xu et al. 2026: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/CainXu2026.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.CainXu2026`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.CainXu2026

section

open FormalRV.Audit.CainXu2026.Compilation FormalRV.Audit.CainXu2026 FormalRV.Audit
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)

/-- **`CainXu2026.qppm` meets its own printed `spec program:` row on a machine with
located logical errors**, as parsed from the file.

At every parameter point meeting the row's parsed `requires`, with the context's `synthEps` table
at least the certified error of a request of each depth (`ctDepthEps`), its `synthBits` and
`tSynth` tables at least the Clifford+T policy's steps of each depth (`ctDepthL`, `ctDepthT`), and
the row read at a fuel at which the program instantiates, whenever the artifact's footprint fits
the machine:

* the ideal program denotes a channel;
* for all rates `pL, pT, pI ≥ 0`, every idle bound `V` and every located realisation `N` of the
  program with at most `V` idle locations on a machine meeting the file's `noise` specification
  (`LocatedGround`), the row holds of `N` in the row's context with `pL`, `pT`, `pI`, the
  program's step counts `N_L`, `N_T` and `N_I = V` bound as the noise specification defines them:
  `ensures … within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)` and
  `outcomes Pr[ ehRecoverable(…) ] ≥ (1 - ehTail(…) - 1/2^ehB) - E - (pL * N_L + pT * N_T +
  pI * N_I)`, with `E` the synthesis budget.

No trace preservation is assumed of `N`: it follows from the model (`artifact_checked`). -/
theorem artifact_meets_printed_spec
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
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env
      cxArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env
      cxArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (v "dim"),
      groundDenote (ctPolicy aenv) cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        cxArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (v "dim") → Square (v "dim")),
      LocatedGround rs (ctPolicy aenv) cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        cxArtifact.prog N V →
      NoisyRow cxRow cxRow_defs (F + 6)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nL)
          (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nT) (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) cxRow_traceNormError N := sorry

end

section

open FormalRV.Audit.CainXu2026.Compilation FormalRV.Audit.CainXu2026 FormalRV.Audit
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)

/-- **`CainXu2026.qppm` under independent stochastic faults.**  Under the hypotheses of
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
        GidneyEkera2021.HoareReadoutEvent.eventRec).re := sorry

end

end FormalRV.Headline.CainXu2026
