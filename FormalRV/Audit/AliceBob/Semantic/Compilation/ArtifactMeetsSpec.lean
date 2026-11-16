import FormalRV.Audit.AliceBob.Semantic.Compilation.ArtifactMeansSource
import FormalRV.Audit.AliceBob.Semantic.Top.TopSemantic
import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactMeetsSpec

/-!
# `AliceBob.qppm` meets the `alicebob` specification

This module follows Gidney2025's `Compilation/ArtifactMeetsSpec`. It composes the pass chain's
endpoint with `S-ACCX` and `S-ACCX-OPEN` (`ground_endpoint_synth_with false .autoOpen`) with the
source's proved row (`Top/TopSemantic.ab_top_semantic_of_assumption2`) by specification transport,
through that module's theorems over pins (`source_semantic_in`, `artifact_meets_row_in`) at
`ab_pins`.

At every parameter point meeting the `requires` of the row `abtrow`, the artifact on disk, read by
`groundDenote` under a certified synthesis policy, meets the approximate contract
`ApproxSemanticAt`: its output is within `ε ≤ Σ eps` (over the instantiated artifact's synthesis
requests), for every observable on the data, of a valid state meeting the row's `ensures` and
`outcomes`.

The hypotheses, besides the row's own (`requires`, context, tables), are those of Gidney2025's
theorem:

* the paper's Assumption 2 on the instance's ideal masked state (`Assumption2 u`) and the
  instance's numeric margin `SuccessMargin u`;
* the admission check (`admitLB`) and the footprint check (`groundFit`), both computations.

The source channel's trace preservation, which the row's validity needs, follows from the same
admission (`GroundChannel.source_tracePres`). `EndToEnd` replaces the admission check by the
gadget contracts.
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
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation (source_semantic_in artifact_meets_row_in)
open FormalRV.Audit.AliceBob.Semantic.Approx (abACmd)
open FormalRV.Audit.AliceBob.Semantic.Top

section point
variable (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
  (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
  (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
  (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
  (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)

include hu ht hb hTab hPmA hPm1A hT hv hr in
/-- **The source the pins compile lowers to the top command around `abACmd`**, at every fuel
above `72` (`ab_top_lower`, read at `abSourceGadgets` and `abSourceProgram`). -/
theorem source_lowering (G : Nat) :
    (elabAt abSourceGadgets aenv (G + 72) env abSourceProgram).toBaseCom aenv (u "dim") env 0 =
      some (topCmd u (abACmd T (uA u) aenv tb)) := by
  rw [← gadgets_are_the_rows, ← program_is_the_row]
  exact ab_top_lower F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr G

include hu hrb ht hb hTab hPmA hPm1A hT hv hr

omit hrb in
/-- **Every source execution at an admitted point meets the `alicebob` row with any `outcomes`
column the lowered program meets.**  The source executes to the lowered program
(`source_lowering`), which preserves trace because the source is admitted (`source_tracePres`), so
`hsem` applies. -/
theorem source_semantic_of (O : Outcomes)
    (hsem : TracePres (topCmd u (abACmd T (uA u) aenv tb)) →
      SemanticAt { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim")
        (topCmd u (abACmd T (uA u) aenv tb)))
    (D n : Nat) (hD : D ≤ u "dim")
    (hadm : ∀ R, dict abSourceProgram = some R →
      AdmitL (AdmitCall abSourceGadgets (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env 0
        R)
    (Cs : BaseCom (u "dim")) (hCs : GAt abSourceGadgets aenv (u "dim") env 0 abSourceProgram Cs) :
    SemanticAt { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim") Cs :=
  source_semantic_in ab_pins _ gDefs (topFuel F u) c aenv env (u "dim") _ 72
    (source_lowering F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr)
    hsem D n hD hadm Cs hCs

/-- **Every source execution at an admitted point meets the `alicebob` row**, under the
paper's Assumption 2 and the instance's margin (`ab_top_semantic_of_assumption2`). -/
theorem source_semantic (hA2 : Assumption2 u) (hmargin : SuccessMargin u) (D n : Nat)
    (hD : D ≤ u "dim")
    (hadm : ∀ R, dict abSourceProgram = some R →
      AdmitL (AdmitCall abSourceGadgets (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env 0
        R)
    (Cs : BaseCom (u "dim")) (hCs : GAt abSourceGadgets aenv (u "dim") env 0 abSourceProgram Cs) :
    SemanticAt abtrow gDefs (topFuel F u) c (u "dim") Cs :=
  source_semantic_of F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr abtrow.outcomes
    (ab_top_semantic_of_assumption2 F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2
      hmargin)
    D n hD hadm Cs hCs

omit hrb in
/-- **`AliceBob.qppm` meets the `alicebob` row with any `outcomes` column the lowered program
meets**, within the synthesis budget of its instantiation, at every parameter point meeting the
row's `requires` where admission and the footprint check pass. -/
theorem artifact_meets_spec_of (O : Outcomes)
    (hsem : TracePres (topCmd u (abACmd T (uA u) aenv tb)) →
      SemanticAt { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim")
        (topCmd u (abACmd T (uA u) aenv tb)))
    (policy : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (D Bmax Rmax ab mb ma n : Nat)
    (hcert : ∀ genv, SynthCert genv aenv (u "dim") D Bmax Rmax policy eps)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict abSourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB abSourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit policy abArtifact.gadgets f F' aenv ab mb ma env abArtifact.prog =
      some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy abArtifact.gadgets f F' aenv (u "dim") ab mb ma env abArtifact.prog =
        some actual ∧
      inst abArtifact.gadgets aenv f env abArtifact.prog = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt { abtrow with outcomes := O } gDefs (topFuel F u) c (u "dim") D
        (pool ma mb (mb + r)) ε actual :=
  artifact_meets_row_in ab_pins _ gDefs (topFuel F u) c aenv env (u "dim") _ 72
    (source_lowering F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr)
    hsem policy eps hpol D Bmax Rmax ab mb ma n hcert hD hA hR hM hadm f F' sites r hfit hsites
    hrec

/-- **`AliceBob.qppm` meets `alicebob`**, within the synthesis budget of its instantiation,
at every parameter point meeting the row's `requires` where admission and the footprint check
pass, under the paper's Assumption 2. -/
theorem artifact_meets_spec (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (policy : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (D Bmax Rmax ab mb ma n : Nat)
    (hcert : ∀ genv, SynthCert genv aenv (u "dim") D Bmax Rmax policy eps)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict abSourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB abSourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit policy abArtifact.gadgets f F' aenv ab mb ma env abArtifact.prog =
      some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy abArtifact.gadgets f F' aenv (u "dim") ab mb ma env abArtifact.prog =
        some actual ∧
      inst abArtifact.gadgets aenv f env abArtifact.prog = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt abtrow gDefs (topFuel F u) c (u "dim") D (pool ma mb (mb + r)) ε actual :=
  artifact_meets_spec_of F c T u aenv env tb hu ht hb hTab hPmA hPm1A hT hv hr abtrow.outcomes
    (ab_top_semantic_of_assumption2 F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2
      hmargin)
    policy eps hpol D Bmax Rmax ab mb ma n hcert hD hA hR hM hadm f F' sites r hfit hsites hrec

end point

#verify_clean source_lowering
#verify_clean source_semantic_of
#verify_clean source_semantic
#verify_clean artifact_meets_spec_of
#verify_clean artifact_meets_spec

end FormalRV.Audit.AliceBob.Compilation
