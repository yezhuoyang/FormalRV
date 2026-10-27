import FormalRV.Audit.Jacinto2026.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Admission.Top
import FormalRV.Audit.Jacinto2026.Semantic.Composition.Top
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Descent.Passes.CczLeaf.CliffordT

/-!
# `Jacinto2026.qppm` meets `jacinto2026`

`artifact_meets_spec_e2e` composes:

* the pins: the artifact is the pass chain's compilation (each Toffoli through one `|CCZ>`,
  `compileKW false .plainOpen`) of the inlined source (`ArtifactIsTheCompilation`);
* the pass chain's endpoint under the certified Clifford+T policy (`ground_endpoint_synth_with`,
  `ct_cert_checked`), within its budget `Σ ctEps`, at most `2·10⁻⁹` per synthesis request
  (`artifact_meets_spec_ct`, by `ct_budget_le`);
* admission of the inlined source at every parameter point meeting the row's `requires`
  (`Admission.libKP`, `Admission.main_admitted`);
* the source row, proved (`Driver.jc_top_semantic_full`), read through the eventual lowering
  (`semanticAt_of_gAt`) and carried from the source to the inlined source by map inlining's
  soundness (`Inlined.inlined_gAt`).

No source contract remains: the hypotheses are the row's `requires` and context, the tables the
program reads (`T`, `KC`, `KCbar`) agreeing with the context's, and the machine's layout — a data
region covering the declared registers (`tBase + bits + recSlots ≤ D`), then the ancilla, record
and measurement regions below `dim`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT
  (ctPolicy ctEps ctPolicy_callFree ct_cert_checked ct_budget_le)
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets jcProgram jcDefs jcTop)
open FormalRV.Audit.Jacinto2026.Driver (jc_req_of_requires jc_top_semantic_full)

/-- Every inlined gadget is closed over its formals and calls only forward, identity-placed and
at its arity. -/
theorem inlined_gadgets_ok : gadgetsOKB jcInlinedGadgets = true := by
  qppm_kernel_rfl

/-- No inlined body uses a raw shift. -/
theorem inlined_shift_free :
    rawShiftFree jcInlinedProgram = true ∧
      jcInlinedGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  refine ⟨?_, ?_⟩ <;> qppm_kernel_rfl

/-- ★★★ **The source row holds of every command the inlined source eventually lowers to**: the
proved row of the source (`jc_top_semantic_full`), through the eventual lowering and map
inlining's soundness. -/
theorem inlined_source_contract (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires) :
    ∀ Cs : BaseCom (v "dim"), GAt jcInlinedGadgets aenv (v "dim") env 0 jcInlinedProgram Cs →
      SemanticAt jcTop jcDefs (F + 6) c (v "dim") Cs := by
  intro Cs hCs
  refine semanticAt_of_gAt (k := 40 + 184 + 13) (reader := venv) (fun f ↦ ?_)
    (inlined_gAt aenv (v "dim") env 0 Cs hCs)
  exact jc_top_semantic_full F f env venv aenv c v T KC KCbar hv hargs hrecord hT hTT hKC hKCb
    hKCT hKCbT hreq

/-- ★★★ **The inlined program is admitted at every point meeting the row's `requires`**, from the
contracts, with the quantum width `tBase + bits`. -/
theorem program_admitted (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T : Nat → Nat) (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires) (D : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D) :
    ∀ R, dict jcInlinedProgram = some R →
      AdmitL (AdmitCall jcInlinedGadgets (SynthOK D aenv) D aenv (v "wExp" + v "wMul" + 6))
        (SynthOK D aenv) D aenv env 0 R := fun R hR ↦ by
  rw [inlined_lit]
  exact admit_of_contractsP (Admission.libKP (v "tBase" + v "bits") D aenv (by omega)) _ env 0 R
    (Admission.main_admitted (v "tBase" + v "bits") D aenv v T env hargs
      (jc_req_of_requires F c v T hv hT hreq) rfl hdata R hR)

/-- ★★★★★★★ **`Jacinto2026.qppm` meets `jacinto2026` at every parameter point meeting the row's
`requires`**: a fitted realisation exists, and every fitted realisation within the machine's
regions meets the row (its `ensures` and `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB}`) within
the certified synthesis budget `Σ ctEps` of the instantiated artifact's requests.  No source
contract, admission or synthesis hypothesis remains. -/
theorem artifact_meets_spec_e2e
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        jcArtifact.prog = some actual ∧
      inst jcArtifact.gadgets aenv f env jcArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt jcTop jcDefs (F + 6) c (v "dim") D (pool ma mb (mb + r)) ε actual := by
  have hadm := program_admitted F env aenv c v T hv hargs hT hreq D hdata
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .plainOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .plainOpen jcInlinedGadgets L :=
    libCompiledW_raw false .plainOpen jcInlinedGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp inlined_shift_free.2 d hd)
  have hE := ground_endpoint_synth_with false .plainOpen jcInlinedGadgets (ctPolicy aenv) (ctEps aenv)
    L aenv (v "dim") D Bmax Rmax ab mb ma env jcInlinedProgram T0
    (ct_cert_checked L aenv (v "dim") D Bmax Rmax) (gadgetsOK_of_b inlined_gadgets_ok) hlib hT0
    inlined_shift_free.1 (ctPolicy_callFree aenv) hD hA hR hM _ hadm
  have hsrc := inlined_source_contract F env venv aenv c v T KC KCbar hv hargs hrecord hT hTT hKC
    hKCb hKCT hKCbT hreq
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

/-- ★★★★★★★ **The same, at most `2·10⁻⁹` per synthesis request** of the instantiated artifact
(`ct_budget_le`). -/
theorem artifact_meets_spec_ct
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        jcArtifact.prog = some actual ∧
      inst jcArtifact.gadgets aenv f env jcArtifact.prog = some Gp ∧
      ε ≤ 2 / 10 ^ 9 * countAll Gp ∧
      ApproxSemanticAt jcTop jcDefs (F + 6) c (v "dim") D (pool ma mb (mb + r)) ε actual := by
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    (artifact_meets_spec_e2e F env venv aenv c v T KC KCbar hv hargs hrecord hT hTT hKC hKCb hKCT
      hKCbT hreq D Bmax Rmax ab mb ma hdata hD hA hR hM).2 f F' sites r hfit hsites hrec
  exact ⟨actual, ε, Gp, hden, hinst, hε.trans (ct_budget_le _ _ _ _ _ _ hinst), happ⟩

/-- ★★★ **The artifact passes the located checker at every admitted, fitted point**, from the pins
and the admission of the inlined source. -/
theorem artifact_checked
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat) (T : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hreq : SProp'.holds jcDefs (F + 6) c jcTop.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    groundOKB (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      jcArtifact.prog = true := by
  have hadm := program_admitted F env aenv c v T hv hargs hT hreq D hdata
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .plainOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .plainOpen jcInlinedGadgets L :=
    libCompiledW_raw false .plainOpen jcInlinedGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp inlined_shift_free.2 d hd)
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  have h := groundOKB_of_admitted_with false .plainOpen jcInlinedGadgets L aenv (v "dim") D Bmax Rmax
    ab mb ma env jcInlinedProgram T0 hlib hT0 hD hA hR hM _ hadm f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at h
  exact h

#verify_clean inlined_gadgets_ok
#verify_clean inlined_shift_free
#verify_clean inlined_source_contract
#verify_clean program_admitted
#verify_clean artifact_meets_spec_e2e
#verify_clean artifact_meets_spec_ct
#verify_clean artifact_checked

end FormalRV.Audit.Jacinto2026.Compilation
