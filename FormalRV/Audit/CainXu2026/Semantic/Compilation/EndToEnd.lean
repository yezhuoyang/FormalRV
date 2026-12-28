import FormalRV.Audit.CainXu2026.Semantic.Compilation.ArtifactMeetsSpec
import FormalRV.Audit.CainXu2026.Semantic.Compilation.Admission.Top
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Descent.Passes.CczLeaf.CliffordT
import FormalRV.Audit.CainXu2026.Semantic.Readout.Fourier.HoareIQFTRequires

/-!
# `CainXu2026.qppm` meets `cainxu2026`, end to end

`artifact_meets_spec_e2e` composes:

* the pins: the artifact is the pass chain's compilation of the source (`ArtifactIsTheCompilation`);
* the pass chain's endpoint under the certified Clifford+T policy, with `S-CCX` and `S-CCX-OPEN`
  (`ground_endpoint_ct_with`);
* admission at every parameter point, from the gadget contracts (`Admission.libK`,
  `Admission.main_admitted`), in place of the per-point computation `admitLB`;
* the proved source row (`CxTop.cx_top_semantic`), by specification transport.

The remaining hypotheses are the row's own (`requires`, the context and the tables) and the
machine's layout: a data region covering the program's declared record register
(`ctrlWire + 1 + recSlots ≤ D`), then the ancilla, record and measurement regions below `dim`.
The conclusion has two parts:

* the artifact's footprint (the ancilla sites and records it uses at the point) is computed, at
  some fuel;
* at every fuel, when that footprint fits the layout (`sites ≤ Bmax`, `r ≤ Rmax`), the artifact
  meets the row's contract within the certified budget `Σ ctEps` of the instantiated artifact's
  synthesis requests: at most `2·10⁻⁹` each (`ct_budget_le`), and at most `ctDepthEps d` for a
  request of depth `d` (`ctEps_le_depth`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ct_budget_le ground_endpoint_ct)
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)

private def runFields : SProp' :=
  ([.cmp .lt (.lit 0) (.var "wMul"), .cmp .lt (.lit 0) (.var "wExp"),
    .cmp .lt (.lit 0) (.var "gSep"), .cmp .eq (.var "gSep") (.var "bits"),
    .cmp .le (.var "W") (.mul (.app "pieceCount" [.var "bits", .var "gSep"]) (.var "gSep"))] :
    List SProp').foldr .and .tt

/-- The window widths are positive and the table word fits one runway piece, decoded from the
row's `requires`. -/
theorem run_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds cxDefs (F + 5) c cxTopReq.requires) :
    0 < v "wMul" ∧ 0 < v "wExp" ∧ v "W" ≤ v "bits" := by
  have hf : SProp'.holds cxDefs (F + 5) c runFields := by
    unfold cxTopReq at htop
    simp only [runFields, List.foldr, SProp'.holds] at htop ⊢
    tauto
  simp only [runFields, List.foldr] at hf
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hf
  have vv (f : Nat) (name : String) := valN_var cxDefs f c name (v name) (hv name)
  have hwM := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv _ "wMul") h1
  have hwE := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv _ "wExp") h2
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vv _ "gSep") h3
  have hgb := eq_of_holds _ _ _ _ _ _ _ (vv _ "gSep") (vv _ "bits") h4
  have pc := ResourceProof.pieceCount_value_at (F + 3) c _ _ _ _ (vv _ "bits") (vv _ "gSep")
    (by omega)
  have hWle := le_of_holds _ _ _ _ _ _ _ (vv _ "W") (evalF_mul_nat _ _ _ _ _ _ _ pc (vv _ "gSep"))
    h5
  have hpc : (v "bits" + v "gSep" - 1) / v "gSep" = 1 := by
    rw [hgb]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hpc, one_mul, hgb] at hWle
  exact ⟨hwM, hwE, hWle⟩

/-- **`CainXu2026.qppm` meets `cainxu2026` at every parameter point meeting the row's
`requires`**, within the certified synthesis budget `Σ ctEps` (at most `2·10⁻⁹` per request), with
no admission or synthesis hypothesis. -/
theorem artifact_meets_spec_e2e
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, FormalRV.Audit.CainXu2026.CxTop.sTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6)
      c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c
    FormalRV.Audit.CainXu2026.CxTop.sTop.requires) (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrlWire" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env
      cxArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env
      cxArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        cxArtifact.prog = some actual ∧
      inst cxArtifact.gadgets aenv f env cxArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt FormalRV.Audit.CainXu2026.CxTop.sTop
      FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c (v "dim") D
        (pool ma mb (mb + r)) ε actual := by
  -- the row's layout, by the audit's own decoders
  have htop : SProp'.holds cxDefs (F + 6) c cxTopReq.requires :=
    (FormalRV.Audit.CainXu2026.CxTop.top_req_iff (F + 6) c).mp hreq
  have htop5 : SProp'.holds cxDefs ((F + 1) + 5) c cxTopReq.requires := htop
  have htop3 : SProp'.holds cxDefs ((F + 3) + 3) c cxTopReq.requires := htop
  have hg := HoareModExpInputLayout.topGeometry_of_top (F + 1) c v hv htop5
  have hx := HoareIQFTAdmission.extra_conditions_of_top (F + 3) c v hv htop3
  have hwin := HoareArithmeticAdmission.windows_of_top (F + 1) c v hv htop5
  have hfitD := HoareArithmeticAdmission.fit_of_top (F + 1) c v hv htop5
  have hrun := run_of_top (F + 1) c v hv htop5
  have hq := HoareIQFTRequires.conditions_of_top (F + 5) c v hv htop
  -- admission, from the contracts
  have hQD : v "ctrlWire" + 1 ≤ D := by omega
  have hadm : ∀ R, dict cxSourceProgram = some R →
      AdmitL (AdmitCall cxSourceGadgets (SynthOK D aenv) D aenv (v "wExp" + v "wMul" + 12))
        (SynthOK D aenv) D aenv env 0 R := fun R hR ↦
    admit_of_contracts (Admission.libK (v "ctrlWire" + 1) D aenv hQD) _ env 0 R
      (Admission.main_admitted (v "ctrlWire" + 1) D aenv v env hargs hg hx.2.2.2.1 hwin.2 hfitD
        hrun hq.cover rfl hdata R hR)
  -- the pins and the endpoint
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hgs := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .plainOpen] at hgs
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hgs
  have hlib : LibCompiledW false .plainOpen cxSourceGadgets L :=
    libCompiledW_raw false .plainOpen cxSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hE := CliffordT.ground_endpoint_ct_with false .plainOpen cxSourceGadgets L aenv
    (v "dim") D Bmax Rmax ab mb ma env
    cxSourceProgram T0 (gadgetsOK_of_b source_gadgets_ok) hlib hT0 source_shift_free.1 hD hA hR
    hM _ hadm
  -- the source row
  have hsrc : ∀ Cs : BaseCom (v "dim"),
      GAt cxSourceGadgets aenv (v "dim") env 0 cxSourceProgram Cs →
      SemanticAt FormalRV.Audit.CainXu2026.CxTop.sTop
        FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c (v "dim") Cs := by
    intro Cs hCs
    refine semanticAt_of_gAt (k := 6 * (v "wExp" + v "wMul") + 48) (reader := venv)
      (fun f ↦ ?_) hCs
    have h := FormalRV.Audit.CainXu2026.CxTop.cx_top_semantic F f env venv aenv c v T tb hv hargs
      hrecord hTT hTB hT hB hreq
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

end FormalRV.Audit.CainXu2026.Compilation
