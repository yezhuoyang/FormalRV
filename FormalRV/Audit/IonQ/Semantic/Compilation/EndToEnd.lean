import FormalRV.Audit.IonQ.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Audit.IonQ.Semantic.Composition.Row
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Descent.Passes.CczLeaf.CliffordT

/-!
# `IonQ.qppm` meets `ionq`

`artifact_meets_spec_e2e` composes, as the other audits do:

* the pins: the artifact is the pass chain's compilation (each Toffoli through one `|CCZ>`,
  `compileKW false .plainOpen`) of the inlined source (`ArtifactIsTheCompilation`);
* the pass chain's endpoint under the certified Clifford+T policy
  (`ground_endpoint_synth_with`, `ct_cert_checked`), within its budget `Σ ctEps`;
* the source row (`Composition/Row.iq_top_semantic`), read through the eventual lowering and
  carried from the source to the inlined source by map inlining's soundness
  (`Inlined.inlined_gAt`).

It concludes that every fitted realisation of the stored `.qppm` meets the row `ionq`, its
`ensures` and `Pr[ iqGood(…) ] ≥ pGoodNum/pGoodDen`, within the synthesis budget of the
instantiated artifact.

Hypotheses that remain, each named:

* `hadm`: the inlined program is admitted at the parameter point.  `Admission/Top` proves it from
  the row's `requires` for a data width that covers the records (`main_admitCall_of_requires`),
  one admission contract a gadget.  It stays a hypothesis here, where the data width is any, and
  `PrintedSpec` discharges it.
* `hcon`: the two callees lower to windows meeting `Contracts.WinOK`.  `Callees` proves the
  lowering, the trace preservation and the avoidance of the readout's records from the
  admission; that the windows read the exponent wires as controls stays a premise
  (`Contracts.WinCtl`).
* `hgood`: the row's bound `pGoodNum/pGoodDen` is at most the probability of a good pair of the
  command the source eventually lowers to (`Row.iqGoodProb`).  The row's bound is the run's own
  probability; `Row.iq_top_success_prob` bounds its mean over the masks.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT
  (ctPolicy ctEps ctPolicy_callFree ct_cert_checked ct_budget_le)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets iqProgram iqDefs iqTop)
open FormalRV.Audit.IonQ.Driver (IqWindows WinOK iqGoodProb iq_top_semantic)

/-- Every inlined gadget is closed over its formals and calls only forward, identity-placed and
at its arity. -/
theorem inlined_gadgets_ok : gadgetsOKB iqInlinedGadgets = true := by
  qppm_kernel_rfl

/-- No inlined body uses a raw shift. -/
theorem inlined_shift_free :
    rawShiftFree iqInlinedProgram = true ∧
      iqInlinedGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  refine ⟨?_, ?_⟩ <;> qppm_kernel_rfl

/-- **The source row holds of the command the inlined source eventually lowers to**, through the
eventual lowering and map inlining's soundness, when the row's bound is at most that command's
probability of a good pair. -/
theorem inlined_source_row (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, iqTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqDefs (F + 6) c width))
    (hreq : SProp'.holds iqDefs (F + 6) c iqTop.requires)
    (hcon : IqWindows (v "dim") aenv env v (fun _ M ↦ WinOK v M)) :
    ∀ Cs : BaseCom (v "dim"), GAt iqInlinedGadgets aenv (v "dim") env 0 iqInlinedProgram Cs →
      (v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) ≤ iqGoodProb v Cs →
      SemanticAt iqTop iqDefs (F + 6) c (v "dim") Cs := by
  intro Cs hCs hgood
  obtain ⟨C, hC, hsem⟩ := iq_top_semantic F env aenv c v hv hargs hrecord hreq hcon
  obtain rfl := GAt.unique hC (inlined_gAt aenv (v "dim") env 0 Cs hCs)
  exact hsem hgood

/-- **`IonQ.qppm` meets `ionq` at every admitted parameter point meeting the row's `requires`**:
a fitted realisation exists, and every fitted realisation within the machine's regions meets the
row (its `ensures` and `Pr[ iqGood(…) ] ≥ pGoodNum/pGoodDen`) within the certified synthesis
budget `Σ ctEps` of the instantiated artifact's requests. -/
theorem artifact_meets_spec_e2e
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, iqTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqDefs (F + 6) c width))
    (hreq : SProp'.holds iqDefs (F + 6) c iqTop.requires)
    (hcon : IqWindows (v "dim") aenv env v (fun _ M ↦ WinOK v M))
    (hgood : ∀ Cs : BaseCom (v "dim"),
      GAt iqInlinedGadgets aenv (v "dim") env 0 iqInlinedProgram Cs →
      (v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) ≤ iqGoodProb v Cs)
    (D Bmax Rmax ab mb ma rk : Nat)
    (hadm : ∀ R, dict iqInlinedProgram = some R →
      AdmitL (AdmitCall iqInlinedGadgets (SynthOK D aenv) D aenv rk) (SynthOK D aenv) D aenv env
        0 R)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) iqArtifact.gadgets f F' aenv ab mb ma env
      iqArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) iqArtifact.gadgets f F' aenv ab mb ma env
      iqArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) iqArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        iqArtifact.prog = some actual ∧
      inst iqArtifact.gadgets aenv f env iqArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt iqTop iqDefs (F + 6) c (v "dim") D (pool ma mb (mb + r)) ε actual := by
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .plainOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .plainOpen iqInlinedGadgets L :=
    libCompiledW_raw false .plainOpen iqInlinedGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp inlined_shift_free.2 d hd)
  have hE := ground_endpoint_synth_with false .plainOpen iqInlinedGadgets (ctPolicy aenv)
    (ctEps aenv) L aenv (v "dim") D Bmax Rmax ab mb ma env iqInlinedProgram T0
    (ct_cert_checked L aenv (v "dim") D Bmax Rmax) (gadgetsOK_of_b inlined_gadgets_ok) hlib hT0
    inlined_shift_free.1 (ctPolicy_callFree aenv) hD hA hR hM _ hadm
  have hsrc : ∀ Cs : BaseCom (v "dim"),
      GAt iqInlinedGadgets aenv (v "dim") env 0 iqInlinedProgram Cs →
      SemanticAt iqTop iqDefs (F + 6) c (v "dim") Cs := fun Cs hCs ↦
    inlined_source_row F env aenv c v hv hargs hrecord hreq hcon Cs hCs (hgood Cs hCs)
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

/-- **The same, at most `2·10⁻⁹` per synthesis request** of the instantiated artifact
(`ct_budget_le`). -/
theorem artifact_meets_spec_ct
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, iqTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqDefs (F + 6) c width))
    (hreq : SProp'.holds iqDefs (F + 6) c iqTop.requires)
    (hcon : IqWindows (v "dim") aenv env v (fun _ M ↦ WinOK v M))
    (hgood : ∀ Cs : BaseCom (v "dim"),
      GAt iqInlinedGadgets aenv (v "dim") env 0 iqInlinedProgram Cs →
      (v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) ≤ iqGoodProb v Cs)
    (D Bmax Rmax ab mb ma rk : Nat)
    (hadm : ∀ R, dict iqInlinedProgram = some R →
      AdmitL (AdmitCall iqInlinedGadgets (SynthOK D aenv) D aenv rk) (SynthOK D aenv) D aenv env
        0 R)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) iqArtifact.gadgets f F' aenv ab mb ma env
      iqArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) iqArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        iqArtifact.prog = some actual ∧
      inst iqArtifact.gadgets aenv f env iqArtifact.prog = some Gp ∧
      ε ≤ 2 / 10 ^ 9 * countAll Gp ∧
      ApproxSemanticAt iqTop iqDefs (F + 6) c (v "dim") D (pool ma mb (mb + r)) ε actual := by
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    (artifact_meets_spec_e2e F env aenv c v hv hargs hrecord hreq hcon hgood D Bmax Rmax
      ab mb ma rk hadm hD hA hR hM).2 f F' sites r hfit hsites hrec
  exact ⟨actual, ε, Gp, hden, hinst, hε.trans (ct_budget_le _ _ _ _ _ _ hinst), happ⟩

/-- **The artifact passes the located checker at every admitted, fitted point**, from the pins
and the admission of the inlined source. -/
theorem artifact_checked (env : VarEnv) (aenv : ArrEnv) (dim : Nat)
    (D Bmax Rmax ab mb ma rk : Nat)
    (hadm : ∀ R, dict iqInlinedProgram = some R →
      AdmitL (AdmitCall iqInlinedGadgets (SynthOK D aenv) D aenv rk) (SynthOK D aenv) D aenv env
        0 R)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) iqArtifact.gadgets f F' aenv ab mb ma env
      iqArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    groundOKB (ctPolicy aenv) iqArtifact.gadgets f F' aenv dim ab mb ma env
      iqArtifact.prog = true := by
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .plainOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .plainOpen iqInlinedGadgets L :=
    libCompiledW_raw false .plainOpen iqInlinedGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp inlined_shift_free.2 d hd)
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  have h := groundOKB_of_admitted_with false .plainOpen iqInlinedGadgets L aenv dim D Bmax Rmax
    ab mb ma env iqInlinedProgram T0 hlib hT0 hD hA hR hM _ hadm f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at h
  exact h

#verify_clean inlined_gadgets_ok
#verify_clean inlined_shift_free
#verify_clean inlined_source_row
#verify_clean artifact_meets_spec_e2e
#verify_clean artifact_meets_spec_ct
#verify_clean artifact_checked

end FormalRV.Audit.IonQ.Compilation
