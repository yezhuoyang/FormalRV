import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.PrintedSpec
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.StochasticSuccess

/-!
# Gidney and Ekerå 2021: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/GidneyEkera2021.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.GidneyEkera2021`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.GidneyEkera2021

section

open FormalRV.Audit.GidneyEkera2021.Compilation FormalRV.Audit.GidneyEkera2021 FormalRV.Audit
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open FormalRV.Shor.EkeraHastad.SourceEvent (nonzeroGoodPairTest)

/-- **`GE2021.qppm` meets its own printed `spec program:` row on a machine with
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
    (hrecord : ∃ width, geRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF geRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds geRow_defs (F + 6) c geRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst geArtifact.gadgets aenv f₀ env geArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      geArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      geArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (v "dim"),
      groundDenote (ctPolicy aenv) geArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        geArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (v "dim") → Square (v "dim")),
      LocatedGround rs (ctPolicy aenv) geArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        geArtifact.prog N V →
      NoisyRow geRow geRow_defs (F + 6)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF geNoise.defs (F + 6) c geNoise.nL)
          (SExpr.evalF geNoise.defs (F + 6) c geNoise.nT) (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) geRow_traceNormError N := sorry

end

section

open FormalRV.Audit.GidneyEkera2021.Compilation FormalRV.Audit.GidneyEkera2021 FormalRV.Audit
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)

/-- **`GE2021.qppm` under independent stochastic faults, evaluated.**  The printed
`success` line with its source bound read: the run recovers with probability at least
`exp(−Λ) · (1 − ehTail − 2^{−ehB} − E)`, `E` the printed synthesis budget. -/
theorem success_probability_fault
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, geRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF geRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds geRow_defs (F + 6) c geRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst geArtifact.gadgets aenv f₀ env geArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      geArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (v "dim") → Square (v "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenv) geArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      geArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (v "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds geRow_defs (F + 6) (zeroCtx F c) (v "dim") geRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (v "dim") (pool ma mb (mb + r)) ρ)
    (h5 : 5 ≤ v "ehL" + v "ehM") :
    Real.exp (-Λ) *
        (1 - FormalRV.Shor.EkeraHastad.Recover.ehTail (v "ehL") (v "ehM") (v "ehA") (v "ehR0") -
          1 / 2 ^ v "ehB" - (SExpr.evalF geRow_defs (F + 6) (zeroCtx F c) readBound).re) ≤
      (eventProb geRow_defs (F + 6) (zeroCtx F c) (v "dim") (N ρ)
        HoareReadoutEvent.eventRec).re := sorry

end

end FormalRV.Headline.GidneyEkera2021
