import FormalRV.Audit.AliceBob.Semantic.Compilation.ArtifactMeetsSpec
import FormalRV.Audit.AliceBob.Semantic.Admission.Top
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Descent.Passes.CczLeaf.CliffordT

/-!
# `AliceBob.qppm` meets `alicebob`, end to end

This module follows Gidney2025's `Compilation/EndToEnd`. `artifact_meets_spec_e2e` composes:

* the pins: the artifact is the pass chain's compilation of the source
  (`ArtifactIsTheCompilation`);
* the pass chain's endpoint under the certified Clifford+T policy, with `S-ACCX` and `S-ACCX-OPEN`
  (`ground_endpoint_ct_with false .autoOpen`);
* admission at every parameter point, from the gadget contracts with both placements
  (`Admission/Top.ab_main_admitCall_of_requires`), in place of the per-point computation
  `admitLB`;
* the source's trace preservation at that admission (`GroundChannel.source_tracePres`) and the
  proved top row (`Top/TopSemantic.ab_top_semantic_of_assumption2`), by specification transport.

The remaining hypotheses are those of Gidney2025's theorem, with the `requires` of `abtrow` in
place of Gidney2025's: the row's own (`requires`, the context and the tables), the paper's
Assumption 2 on the instance's ideal masked state (`Assumption2 u`), the instance's numeric
margin `SuccessMargin u`, and the machine's layout: a data region covering the declared record
register (`recTop ≤ D`), then the ancilla, record and measurement regions below `dim`. The
conclusion has two parts:

* the artifact's footprint is computed, at some fuel;
* at every fuel, when that footprint fits the layout, the artifact meets the row's contract within
  the certified budget `Σ ctEps` of the instantiated artifact's synthesis requests.

`source_admitted` is the admission in the form the endpoint reads it, and `PrintedSpec` uses it
again for the located checker. `artifact_meets_row_e2e` is the same composition for any row the
source's executions meet, read in any definition table: `PrintedSpec` takes it at the artifact's
own table, which holds three `define`s more than the source rows' table.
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
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ground_endpoint_ct)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow)
open FormalRV.Audit.AliceBob.Semantic.Admission (ab_main_admitCall_of_requires)

/-- **The source the pins compile is admitted at every parameter point meeting the row's
`requires`**, with the chain's call rule at call depth `12` and any data width covering the
record register (`Admission/Top.ab_main_admitCall_of_requires`, read at `abSourceGadgets` and
`abSourceProgram`). -/
theorem source_admitted (D : Nat) (aenv : ArrEnv) (FL : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hr : SProp'.holds gDefs FL c abtrow.requires) (env : VarEnv)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s) (hdata : u "recTop" ≤ D) :
    ∀ R, dict abSourceProgram = some R →
      AdmitL (AdmitCall abSourceGadgets (SynthOK D aenv) D aenv 12) (SynthOK D aenv) D aenv env 0
        R := by
  rw [← gadgets_are_the_rows, ← program_is_the_row]
  exact ab_main_admitCall_of_requires D aenv FL c u hu hr env hv hdata

/-- **`AliceBob.qppm` meets any row its source's executions meet**, at every parameter point
meeting the `requires` of `abtrow`, within the certified synthesis budget `Σ ctEps`: the pins, the
endpoint under the Clifford+T policy and the admission from the contracts (`source_admitted`),
with the source row `hsrc` in any definition table, at any fuel and in any context. -/
theorem artifact_meets_row_e2e (b : SpecBlock) (de : DefEnv) (fuel : Nat) (cr : Ctx)
    (FL : Nat) (c : Ctx) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hsrc : ∀ Cs : BaseCom (u "dim"),
      GAt abSourceGadgets aenv (u "dim") env 0 abSourceProgram Cs →
        SemanticAt b de fuel cr (u "dim") Cs) :
    (∃ f F' sites r, groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        abArtifact.prog = some actual ∧
      inst abArtifact.gadgets aenv f env abArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt b de fuel cr (u "dim") D (pool ma mb (mb + r)) ε actual := by
  -- admission, from the contracts
  have hadm := source_admitted D aenv FL c u hu hr env hv hdata
  -- the pins and the endpoint
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen abSourceGadgets L :=
    libCompiledW_raw false .autoOpen abSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hE := CliffordT.ground_endpoint_ct_with false .autoOpen abSourceGadgets L aenv (u "dim") D
    Bmax Rmax ab mb ma env
    abSourceProgram T0 (gadgetsOK_of_b source_gadgets_ok) hlib hT0 source_shift_free.1 hD hA
    hR hM _ hadm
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

/-- **`AliceBob.qppm` meets `alicebob` at every parameter point meeting the row's `requires`**,
within the certified synthesis budget `Σ ctEps`, under the paper's Assumption 2, with no
admission, synthesis or footprint hypothesis. -/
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
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        abArtifact.prog = some actual ∧
      inst abArtifact.gadgets aenv f env abArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt abtrow gDefs (topFuel F u) c (u "dim") D (pool ma mb (mb + r)) ε actual :=
  artifact_meets_row_e2e abtrow gDefs (topFuel F u) c (topFuel F u) c u aenv env hu hv hr D Bmax
    Rmax ab mb ma hdata hD hA hR hM
    (source_semantic F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2 hmargin D 12
      (by omega) (source_admitted D aenv (topFuel F u) c u hu hr env hv hdata))

#verify_clean source_admitted
#verify_clean artifact_meets_row_e2e
#verify_clean artifact_meets_spec_e2e

end FormalRV.Audit.AliceBob.Compilation
