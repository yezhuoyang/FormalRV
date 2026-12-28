import FormalRV.Audit.AliceBob.Semantic.Compilation.CatEndToEnd
import FormalRV.Audit.AliceBob.Semantic.Validation.PointFault
import FormalRV.Audit.AliceBob.Resource.Logical.ToffoliCount

/-!
# Cat qubits (Alice & Bob): headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/AliceBob.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.AliceBob`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.AliceBob

section

open FormalRV.Audit.AliceBob.Compilation FormalRV.Audit.AliceBob FormalRV.Audit
open FormalRV.Audit.Gidney2025
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps)
open FormalRV.QParamPPM.MeasureResetCore (SuppAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation.Admission (TopNumX)
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow abtrow_assumes)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_top_num)
open FormalRV.Audit.AliceBob.Semantic.Admission (ab_top_numX)
open FormalRV.Audit.AliceBob.Semantic.Clean (Lay)

/-- **`AliceBobCat.qppm` meets `alicebob` at every parameter point meeting the row's `requires`**,
within the certified synthesis budget `Σ ctEps`, under the paper's Assumption 2, with no admission,
synthesis, footprint or clean-target hypothesis: the hypotheses of `artifact_meets_spec_e2e`, the
cat artifact, the Toffoli form `.andOpen`, and the clean premise proved (`source_ccx_clean`). -/
theorem cat_artifact_meets_spec_e2e
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) catArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        catArtifact.prog = some actual ∧
      inst catArtifact.gadgets aenv f env catArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt abtrow gDefs (topFuel F u) c (u "dim") D (pool ma mb (mb + r)) ε actual := sorry

end

section

open FormalRV.Audit.AliceBob.Semantic.Validation FormalRV.Audit.AliceBob.Semantic FormalRV.Audit.AliceBob FormalRV.Audit
open FormalRV.Audit.Gidney2025
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation (gradBound)
open FormalRV.Audit.Gidney2025.PaperPointEndToEnd (ArrAg holdsA_congr arK spArK synthArrs
  synthNames defs_fresh_K)
open FormalRV.Audit.AliceBob.Compilation
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow)

/-- **The success probability at the paper's point.**  Under the paper's Assumption 2, every
realisation of the compiled artifact whose locations' fault budget is at most `0.1851`
(`ab_budget`: the locations of a run at the paper's rates) gives the Ekerå–Håstad good pair with
probability at least `0.1038` per run, from every admitted input. -/
theorem success_at_point (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) abArtifact.gadgets f F' aenvS ab mb ma params
      abArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) abArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      abArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 1851 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (1038 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re := sorry

end

section

open FormalRV.Audit.AliceBob.ResourceCount FormalRV.Audit.AliceBob FormalRV.Audit
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq cost_call_forRange_const)
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.Audit.AliceBob.Semantic
open FormalRV.Audit.AliceBob.Semantic.OnePrime (g25_call_elab abOnePrime_defines abOnePrimeBody
  abOnePrimeBody_substE parkCall)
open FormalRV.Audit.AliceBob.Semantic.Primes (abPrimes_defines abPrimesBody abPrimesBody_substE
  abStepCall)
open FormalRV.Audit.AliceBob.Semantic.Approx (abApproxModexp_defines abApproxBody
  abApproxBody_substE)
open FormalRV.Audit.AliceBob.Semantic.Top (abProgC abProgC_eq)
open FormalRV.Audit.AliceBob.Semantic.Validation

/-- **The parsed program at the point of `Semantic/Validation`**, its environment `params` and
its arrays `aenvS` (the constructed lookup tables and the 22,658 primes of the residue system),
has 824,213,094 Toffoli gates. -/
theorem alicebob_toffoli_at_paper_point (f : Nat) (lenv : VarEnv) :
    ∃ c : Cost, (elabAt abGadgets aenvS (f + 66) params abProgC).costN? 0 lenv aenvS = some c
      ∧ c.toff = 824213094 ∧ c.t = 7 * 824213094 + 1 ∧ c.rot = 22 := sorry

end

end FormalRV.Headline.AliceBob
