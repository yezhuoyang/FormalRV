import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactMeetsSpec
import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Top
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Descent.Passes.CczLeaf.CliffordT

/-!
# `Gidney2025.qppm` meets `gidney2025`, end to end

`artifact_meets_spec_e2e` composes:

* the pins: the artifact is the pass chain's compilation of the source (`ArtifactIsTheCompilation`);
* the pass chain's endpoint under the certified Clifford+T policy, with `S-ACCX` and `S-ACCX-OPEN`
  (`ground_endpoint_ct_with false .autoOpen`);
* admission at every parameter point, from the gadget contracts with both placements
  (`Admission.main_admitCall_of_requires`), in place of the per-point computation `admitLB`;
* the source's trace preservation at that admission (`GroundChannel.source_tracePres`) and the
  proved top row (`TopRow4`, through `TopSemantic.top_semantic`), by specification transport.

The remaining hypotheses are the row's own (`requires`, the context and the tables),
the paper's Assumption 2 on the instance's ideal masked state (`Assumption2 u`,
  `Composition/Success/TopAssumption2`: the paper does not prove it, nor does this audit) and the
  instance's numeric margin `SuccessMargin u` (the readout gap of theorem T7 is proved from the
  `requires`, `Composition/Success/TopReadoutGap.readoutGap_of_top`, and is no hypothesis),
and the machine's layout: a data region covering
the declared record register (`recTop ≤ D`), then the ancilla, record and measurement regions below
`dim`.  The conclusion has two parts:

* the artifact's footprint is computed, at some fuel;
* at every fuel, when that footprint fits the layout, the artifact meets the row's contract within
  the certified budget `Σ ctEps` of the instantiated artifact's synthesis requests.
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
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ground_endpoint_ct)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed

/-- **`Gidney2025.qppm` meets `gidney2025` at every parameter point meeting the row's
`requires`**, within the certified synthesis budget `Σ ctEps`, under the paper's Assumption 2, with
no admission, synthesis or footprint hypothesis. -/
theorem artifact_meets_spec_e2e
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
        g25Artifact.prog = some actual ∧
      inst g25Artifact.gadgets aenv f env g25Artifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt trow gDefs (topFuel F u) c (u "dim") D (pool ma mb (mb + r)) ε actual := by
  -- admission, from the contracts
  have hadm := Admission.main_admitCall_of_requires D aenv (topFuel F u) c u hu hr env hv hdata
  -- the pins and the endpoint
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen g25SourceGadgets L :=
    libCompiledW_raw false .autoOpen g25SourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hE := CliffordT.ground_endpoint_ct_with false .autoOpen g25SourceGadgets L aenv (u "dim") D
    Bmax Rmax ab mb ma env
    g25SourceProgram T0 (gadgetsOK_of_b source_gadgets_ok) hlib hT0 source_shift_free.1 hD hA
    hR hM _ hadm
  -- the source row
  have hsrc := source_semantic F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2 hmargin D 12
    (by omega) hadm
  refine ⟨?_, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  · obtain ⟨f, F', sites, r, h⟩ := hE.1
    rw [hLp, hTp] at h
    exact ⟨f, F', sites, r, h⟩
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    endpoint_spec hE hsrc f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at hden hinst
  exact ⟨actual, ε, Gp, hden, hinst, hε, happ⟩

#verify_clean artifact_meets_spec_e2e

end FormalRV.Audit.Gidney2025.Compilation
