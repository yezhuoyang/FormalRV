import FormalRV.Audit.Gidney2025Fixed.Semantic.Compilation.StochasticSuccess

/-!
# Gidney 2025, repaired program: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/Gidney2025Fixed.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.Gidney2025Fixed`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.Gidney2025Fixed

section

open FormalRV.Audit.Gidney2025Fixed.Compilation FormalRV.Audit.Gidney2025Fixed FormalRV.Audit
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.Audit.Gidney2025Fixed.PointTables (pctx params)
open FormalRV.Audit.Gidney2025Fixed.PointSuccess (uS aenvS point_success_fault)

/-- **The success probability at the Gidney2025Fixed point.** Under the paper's Assumption 2
for the recoverable event, every realisation of the compiled artifact whose locations' fault budget
is at most `0.129` (`gf_budget`: the System row at the rates above) recovers the logarithm with
probability at least `0.7796` per run, from every admitted input. -/
theorem success_at_point
    (hA2 : Assumption2On (recEv (2 ^ 1030) (2 ^ 1006) uS) uS)
    (D Bmax Rmax ab mb ma n : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenvS
      (admitCallB g25SourceGadgets D aenvS (synthOKB D aenvS) n) (synthOKB D aenvS) params 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) g25Artifact.gadgets f F' aenvS ab mb ma params
      g25Artifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) g25Artifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      g25Artifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 129 / 1000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") trow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (7796 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) (recPred (2 ^ 1030) (2 ^ 1006))).re := sorry

end

end FormalRV.Headline.Gidney2025Fixed
