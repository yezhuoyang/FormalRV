import FormalRV.Audit.AliceBob.Semantic.Compilation.ArtifactMeetsSpec
import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactMeetsSpecCT

/-!
# `AliceBob.qppm` meets `alicebob` under the Clifford+T policy

This module follows Gidney2025's `Compilation/ArtifactMeetsSpecCT`: `artifact_meets_spec` with the
synthesis policy fixed to `CliffordT.ctPolicy`, which is certified with no hypothesis
(`ct_cert_checked`, from kernel-checked word certificates) and whose bodies call no gadget
(`ctPolicy_callFree`). The approximation error is at most `2·10⁻⁹` per synthesis request of the
instantiated artifact (`ct_budget_le`).

This is the compiler's approximation only. The paper's own source-level approximations (truncated
residues, deviant shots) are inside the proved source rows and Assumption 2; they are not counted
again here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Compilation

open FormalRV.Audit.Gidney2025
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT
  (ctPolicy ctEps ctPolicy_callFree ct_cert_checked ct_budget_le)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Approx (abACmd)
open FormalRV.Audit.AliceBob.Semantic.Top

/-- **`AliceBob.qppm` meets the `alicebob` row with any `outcomes` column the lowered program
meets, under the Clifford+T policy**, within `2·10⁻⁹` per synthesis request of its instantiation,
at every parameter point meeting the row's `requires` where admission and the footprint check
pass. No synthesis hypothesis remains. -/
theorem artifact_meets_spec_ct_of
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires) (O : Outcomes)
    (hsem : TracePres (topCmd u (abACmd T (uA u) aenv tb)) →
      SemanticAt { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim")
        (topCmd u (abACmd T (uA u) aenv tb)))
    (D Bmax Rmax ab mb ma n : Nat)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict abSourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB abSourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        abArtifact.prog = some actual ∧
      inst abArtifact.gadgets aenv f env abArtifact.prog = some Gp ∧
      ε ≤ 2 / 10 ^ 9 * countAll Gp ∧
      ApproxSemanticAt { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim") D
        (pool ma mb (mb + r)) ε actual := by
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    artifact_meets_spec_of F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr O hsem
      (ctPolicy aenv) (ctEps aenv) (ctPolicy_callFree aenv) D Bmax Rmax ab mb ma n
      (fun genv ↦ ct_cert_checked genv aenv (u "dim") D Bmax Rmax) hD hA hR hM hadm f F' sites r
      hfit hsites hrec
  exact ⟨actual, ε, Gp, hden, hinst, hε.trans (ct_budget_le _ _ _ _ _ _ hinst), happ⟩

/-- **`AliceBob.qppm` meets `alicebob` under the Clifford+T policy**, within `2·10⁻⁹` per
synthesis request of its instantiation, at every parameter point meeting the row's `requires`
where admission and the footprint check pass, under the paper's Assumption 2. No synthesis
hypothesis remains. -/
theorem artifact_meets_spec_ct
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
    (D Bmax Rmax ab mb ma n : Nat)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict abSourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB abSourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        abArtifact.prog = some actual ∧
      inst abArtifact.gadgets aenv f env abArtifact.prog = some Gp ∧
      ε ≤ 2 / 10 ^ 9 * countAll Gp ∧
      ApproxSemanticAt abtrow gDefs (topFuel F u) c (u "dim") D (pool ma mb (mb + r)) ε actual :=
  artifact_meets_spec_ct_of F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr
    abtrow.outcomes
    (ab_top_semantic_of_assumption2 F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2
      hmargin)
    D Bmax Rmax ab mb ma n hD hA hR hM hadm f F' sites r hfit hsites hrec

#verify_clean artifact_meets_spec_ct_of
#verify_clean artifact_meets_spec_ct

end FormalRV.Audit.AliceBob.Compilation
