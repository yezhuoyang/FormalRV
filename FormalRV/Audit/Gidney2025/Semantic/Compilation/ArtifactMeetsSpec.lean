import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactMeansSource
import FormalRV.Audit.Gidney2025.Semantic.Compilation.TopSemantic
import FormalRV.Descent.Passes.Ground.GroundSpec

/-!
# `Gidney2025.qppm` meets the `gidney2025` specification

The pass chain's endpoint with `S-ACCX` and `S-ACCX-OPEN`
(`ground_endpoint_synth_with false .autoOpen`) composed with the source's proved row (`TopSemantic.top_semantic`, from `TopRow4`) by specification transport
(`endpoint_spec`).

At every parameter point meeting the row's `requires`, the artifact on disk, read by
`groundDenote` under a certified synthesis policy, meets the approximate contract
`ApproxSemanticAt`: its output is within `ε ≤ Σ eps` (over the instantiated artifact's synthesis
requests), for every observable on the data, of a valid state meeting the row's `ensures` and
`outcomes`.

The hypotheses, besides the row's own (`requires`, context, tables):

* the paper's Assumption 2 on the instance's ideal masked state (`Assumption2 u`,
  `Composition/TopAssumption2`: the paper does not prove it, nor does this audit) and the
  instance's numeric margin `SuccessMargin u` (the readout gap of theorem T7 is proved from the
  `requires`, `Composition/TopReadoutGap.readoutGap_of_top`, and is no hypothesis);
* the admission check (`admitLB`) and the footprint check (`groundFit`), both computations, as in
  GidneyEkera2021's `ArtifactMeetsSpec`.

The source channel's trace preservation, which the row's validity needs, follows from the same
admission (`GroundChannel.source_tracePres`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation

open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open ApproxFramed (aCmd)
open FormalRV.Audit.Gidney2025.TopFramed

theorem gadgets_are_the_rows : ResourceProof.gGadgets = g25SourceGadgets := rfl

theorem program_is_the_row : ResourceProof.gProgC = g25SourceProgram := rfl

section generic
variable {SG : GadgetEnv} {SP : Circ} {A : QppmFile} (hP : ArtifactPins SG SP A)
include hP

/-- ★★★★ **Every source execution at an admitted point meets a row the lowered program meets**,
for any source with pins: the source executes to its lowering `C` (`hlow`), which preserves trace
because the source is admitted (`source_tracePres`), so `hsem` applies. -/
theorem source_semantic_in (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (aenv : ArrEnv)
    (env : VarEnv) (dim : Nat) (C : BaseCom dim) (k : Nat)
    (hlow : ∀ G, (elabAt SG aenv (G + k) env SP).toBaseCom aenv dim env 0 = some C)
    (hsem : TracePres C → SemanticAt b de fuel c dim C)
    (D n : Nat) (hD : D ≤ dim)
    (hadm : ∀ R, dict SP = some R →
      AdmitL (AdmitCall SG (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env 0 R)
    (Cs : BaseCom dim) (hCs : GAt SG aenv dim env 0 SP Cs) :
    SemanticAt b de fuel c dim Cs := by
  obtain ⟨T0, hT0, -⟩ := Option.map_eq_some_iff.mp hP.prog
  have hg := hP.gadgets
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, -⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen SG L :=
    libCompiledW_raw false .autoOpen SG L hL
      (fun d hd ↦ List.all_eq_true.mp hP.shift.2 d hd)
  -- a body the chain compiles has a dictionary IR: `compileKW` starts with `dict`
  have hdict : ∀ (b : Circ) (Tb : QParamPPMAST), compileKW false .autoOpen b = some Tb →
      ∃ R, dict b = some R := by
    intro b Tb hTb
    simp only [compileKW, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hTb
    obtain ⟨R, hR, -⟩ := hTb
    exact ⟨R, hR⟩
  have htp : TracePres Cs :=
    source_tracePres D hD (gadgetsOK_of_b hP.ok)
      (fun g d hd ↦ by
        obtain ⟨pg, -, -, hcomp, hshift⟩ := hlib g d hd
        exact ⟨hdict _ _ hcomp, hshift⟩) n env
      SP hP.shift.1 hadm (hdict _ _ hT0) hCs
  obtain ⟨f, hf⟩ := hCs
  have e : Cs = C := Option.some.inj ((hf (f + k) (by omega) env).symm.trans (hlow f))
  subst e
  exact hsem htp

/-- ★★★★★ **An artifact with pins meets a row its source's lowering meets**, within the synthesis
budget of its instantiation, at every parameter point where admission and the footprint check
pass. -/
theorem artifact_meets_row_in (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (aenv : ArrEnv) (env : VarEnv) (dim : Nat) (C : BaseCom dim) (k : Nat)
    (hlow : ∀ G, (elabAt SG aenv (G + k) env SP).toBaseCom aenv dim env 0 = some C)
    (hsem : TracePres C → SemanticAt b de fuel c dim C)
    (policy : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (D Bmax Rmax ab mb ma n : Nat)
    (hcert : ∀ genv, SynthCert genv aenv dim D Bmax Rmax policy eps)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hadm : (dict SP).map (fun R ↦ admitLB D aenv
      (admitCallB SG D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) = some true)
    (f F' sites r : Nat)
    (hfit : groundFit policy A.gadgets f F' aenv ab mb ma env A.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy A.gadgets f F' aenv dim ab mb ma env A.prog = some actual ∧
      inst A.gadgets aenv f env A.prog = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt b de fuel c dim D (pool ma mb (mb + r)) ε actual := by
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp hP.prog
  have hg := hP.gadgets
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen SG L :=
    libCompiledW_raw false .autoOpen SG L hL
      (fun d hd ↦ List.all_eq_true.mp hP.shift.2 d hd)
  have hadm' : ∀ R, dict SP = some R →
      AdmitL (AdmitCall SG (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env 0 R := by
    intro R hR
    have h := hadm
    rw [hR, Option.map_some, Option.some.injEq] at h
    exact admit_of_b SG n env 0 R h
  have hE := ground_endpoint_synth_with false .autoOpen SG policy eps L aenv dim
    D Bmax Rmax ab mb ma env SP T0 (hcert L) (gadgetsOK_of_b hP.ok) hlib hT0
    hP.shift.1 hpol hD hA hR hM n hadm'
  have hsrc := source_semantic_in hP b de fuel c aenv env dim C k hlow hsem D n (by omega) hadm'
  have hfit' : groundFit policy (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    endpoint_spec hE hsrc f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at hden hinst
  exact ⟨actual, ε, Gp, hden, hinst, hε, happ⟩

end generic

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
  (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
include hu hrb ht hb hTab hPmA hPm1A hT hv hr

/-- ★★★★ **Every source execution at an admitted point meets the `gidney2025` row with any
`outcomes` column the lowered program meets.**  The source executes to the lowered program `topCmd`
(`top_lowering`), which preserves trace because the source is admitted (`source_tracePres`), so
`hsem` applies. -/
theorem source_semantic_of (O : Outcomes)
    (hsem : TracePres (topCmd u (aCmd T (uA u) aenv tb)) →
      SemanticAt { trow with outcomes := O } gDefs (topFuel F u) c (u "dim")
        (topCmd u (aCmd T (uA u) aenv tb)))
    (D n : Nat) (hD : D ≤ u "dim")
    (hadm : ∀ R, dict g25SourceProgram = some R →
      AdmitL (AdmitCall g25SourceGadgets (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env 0
        R)
    (Cs : BaseCom (u "dim")) (hCs : GAt g25SourceGadgets aenv (u "dim") env 0 g25SourceProgram Cs) :
    SemanticAt { trow with outcomes := O } gDefs (topFuel F u) c (u "dim") Cs :=
  source_semantic_in g25_pins _ gDefs (topFuel F u) c aenv env (u "dim") _ 72
    (fun G ↦ by
      rw [← gadgets_are_the_rows, ← program_is_the_row]
      exact top_lowering F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr G)
    hsem D n hD hadm Cs hCs

/-- ★★★★ **Every source execution at an admitted point meets the `gidney2025` row**, under the
paper's Assumption 2 and the instance's margin (`top_semantic`). -/
theorem source_semantic (hA2 : Assumption2 u) (hmargin : SuccessMargin u) (D n : Nat)
    (hD : D ≤ u "dim")
    (hadm : ∀ R, dict g25SourceProgram = some R →
      AdmitL (AdmitCall g25SourceGadgets (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env 0
        R)
    (Cs : BaseCom (u "dim")) (hCs : GAt g25SourceGadgets aenv (u "dim") env 0 g25SourceProgram Cs) :
    SemanticAt trow gDefs (topFuel F u) c (u "dim") Cs :=
  source_semantic_of F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr trow.outcomes
    (top_semantic F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2 hmargin)
    D n hD hadm Cs hCs

/-- ★★★★★ **`Gidney2025.qppm` meets the `gidney2025` row with any `outcomes` column the lowered
program meets**, within the synthesis budget of its instantiation, at every parameter point
meeting the row's `requires` where admission and the footprint check pass. -/
theorem artifact_meets_spec_of (O : Outcomes)
    (hsem : TracePres (topCmd u (aCmd T (uA u) aenv tb)) →
      SemanticAt { trow with outcomes := O } gDefs (topFuel F u) c (u "dim")
        (topCmd u (aCmd T (uA u) aenv tb)))
    (policy : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (D Bmax Rmax ab mb ma n : Nat)
    (hcert : ∀ genv, SynthCert genv aenv (u "dim") D Bmax Rmax policy eps)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB g25SourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit policy g25Artifact.gadgets f F' aenv ab mb ma env g25Artifact.prog =
      some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env g25Artifact.prog =
        some actual ∧
      inst g25Artifact.gadgets aenv f env g25Artifact.prog = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt { trow with outcomes := O } gDefs (topFuel F u) c (u "dim") D
        (pool ma mb (mb + r)) ε actual :=
  artifact_meets_row_in g25_pins _ gDefs (topFuel F u) c aenv env (u "dim") _ 72
    (fun G ↦ by
      rw [← gadgets_are_the_rows, ← program_is_the_row]
      exact top_lowering F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr G)
    hsem policy eps hpol D Bmax Rmax ab mb ma n hcert hD hA hR hM hadm f F' sites r hfit hsites
    hrec

/-- ★★★★★ **`Gidney2025.qppm` meets `gidney2025`**, within the synthesis budget of its
instantiation, at every parameter point meeting the row's `requires` where admission and the
footprint check pass, under the paper's Assumption 2. -/
theorem artifact_meets_spec (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (policy : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (D Bmax Rmax ab mb ma n : Nat)
    (hcert : ∀ genv, SynthCert genv aenv (u "dim") D Bmax Rmax policy eps)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB g25SourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit policy g25Artifact.gadgets f F' aenv ab mb ma env g25Artifact.prog =
      some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env g25Artifact.prog =
        some actual ∧
      inst g25Artifact.gadgets aenv f env g25Artifact.prog = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt trow gDefs (topFuel F u) c (u "dim") D (pool ma mb (mb + r)) ε actual :=
  artifact_meets_spec_of F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr trow.outcomes
    (top_semantic F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2 hmargin)
    policy eps hpol D Bmax Rmax ab mb ma n hcert hD hA hR hM hadm f F' sites r hfit hsites hrec

end point

#verify_clean source_semantic_in
#verify_clean artifact_meets_row_in
#verify_clean source_semantic_of
#verify_clean source_semantic
#verify_clean artifact_meets_spec_of
#verify_clean artifact_meets_spec

end FormalRV.Audit.Gidney2025.Compilation
