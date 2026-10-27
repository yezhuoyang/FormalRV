import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.ArtifactMeetsSpec
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.Admission.Top
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Descent.Passes.CczLeaf.CliffordT

/-!
# `GE2021.qppm` meets `ge2021Ideal`, end to end

`artifact_meets_spec_e2e` composes:

* the pins: the artifact is the pass chain's compilation of the source (`ArtifactIsTheCompilation`);
* the pass chain's endpoint under the certified Clifford+T policy, with `S-ACCX` and `S-ACCX-OPEN`
  (`ground_endpoint_ct_with false .autoOpen`);
* admission at every parameter point, from the gadget contracts (`Admission.libK`,
  `Admission.main_admitted`), in place of the per-point computation `admitLB`;
* the proved source row with runways (`GERunway.rw_top_semantic`), by specification transport.

The remaining hypotheses are the row's own (`requires`, the context and the tables) and the
machine's layout: a data region covering the program's declared registers
(`ctrl + 1 + recSlots ≤ D`), then the ancilla, record and measurement regions below `dim`.  The conclusion has two parts:

* the artifact's footprint (the ancilla sites and records it uses at the point) is computed, at
  some fuel;
* at every fuel, when that footprint fits the layout (`sites ≤ Bmax`, `r ≤ Rmax`), the artifact
  meets the row's contract within the certified budget `Σ ctEps` of the instantiated artifact's
  synthesis requests: at most `2·10⁻⁹` each (`ct_budget_le`), and at most `ctDepthEps d` for a
  request of depth `d` (`ctEps_le_depth`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ct_budget_le ground_endpoint_ct)

/-- ★★★★★★★ **`GE2021.qppm` meets `ge2021Ideal` at every parameter point meeting the row's
`requires`**, within the certified synthesis budget `Σ ctEps` (at most `2·10⁻⁹` per request), with
no admission or synthesis hypothesis. -/
theorem artifact_meets_spec_e2e
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, GEFullStatePilot.newTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF GEFullStatePilot.newDefs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds GEFullStatePilot.newDefs (F + 6) c GEFullStatePilot.newTop.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      geArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) geArtifact.gadgets f F' aenv ab mb ma env
      geArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) geArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        geArtifact.prog = some actual ∧
      inst geArtifact.gadgets aenv f env geArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt GEFullStatePilot.newTop GEFullStatePilot.newDefs (F + 6) c (v "dim") D
        (pool ma mb (mb + r)) ε actual := by
  -- the row's layout, by the audit's own decoder
  have Rq := GERunway.rw_req_of_requires F c v T tb hv hT hB hreq
  -- admission, from the contracts
  have hQD : v "ctrl" + 1 ≤ D := by omega
  have hadm : ∀ R, dict geSourceProgram = some R →
      AdmitL (AdmitCall geSourceGadgets (SynthOK D aenv) D aenv (v "wExp" + v "wMul" + 9))
        (SynthOK D aenv) D aenv env 0 R := fun R hR ↦
    admit_of_contracts (Admission.libK (v "ctrl" + 1) D aenv hQD) _ env 0 R
      (Admission.main_admitted (v "ctrl" + 1) D aenv v T tb env hargs Rq rfl hdata R hR)
  -- the pins and the endpoint
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen geSourceGadgets L :=
    libCompiledW_raw false .autoOpen geSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hE := CliffordT.ground_endpoint_ct_with false .autoOpen geSourceGadgets L aenv (v "dim") D
    Bmax Rmax ab mb ma env
    geSourceProgram T0 (gadgetsOK_of_b source_gadgets_ok) hlib hT0 source_shift_free.1 hD hA hR
    hM _ hadm
  -- the source row
  have hsrc : ∀ Cs : BaseCom (v "dim"),
      GAt geSourceGadgets aenv (v "dim") env 0 geSourceProgram Cs →
      SemanticAt GEFullStatePilot.newTop GEFullStatePilot.newDefs (F + 6) c (v "dim") Cs := by
    intro Cs hCs
    refine semanticAt_of_gAt (k := 6 * (v "wExp" + v "wMul") + 50) (reader := venv)
      (fun f ↦ ?_) hCs
    have h := GERunway.rw_top_semantic F f env venv aenv c v T tb hv hargs hrecord hTT hTB
      hT hB hreq
    rwa [gadgets_are_the_rows, program_is_the_row] at h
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

end FormalRV.Audit.GidneyEkera2021.Compilation
