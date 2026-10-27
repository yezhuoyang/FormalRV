import FormalRV.Audit.Zhou2025.Semantic.Compilation.Admission
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Descent.Passes.CczLeaf.CliffordT

/-!
# `Zhou2025.qppm` meets `zhou2025`, given the source contract

`artifact_meets_spec_e2e` composes:

* the pins: the artifact is the pass chain's compilation of the source (`ArtifactIsTheCompilation`,
  each Toffoli through one `|AutoCCZ>`, `.autoOpen`);
* the pass chain's endpoint under the certified Clifford+T policy
  (`ground_endpoint_ct_with false .autoOpen`);
* admission at every parameter point meeting the row's `requires`, from the contracts
  (`Admission.libKP`, `Admission.main_admitted`);
* the source contract, by specification transport (`endpoint_spec`).

The source contract is this module's premise: `SourceContract`, every elaboration of the source
program at the point meets `zhou2025`'s row (its `ensures` and its `outcomes`,
`Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB}`).  The recycled-window driver's semantic proof
discharges it (`Driver.source_contract`, through `sourceContract_of_elab`, as GE2021's
`GERunway.rw_top_semantic` is read through `semanticAt_of_gAt`); `StochasticSuccess.source_holds`
reads it off the row's premises.

The remaining hypotheses are the row's `requires` and context, and the machine's layout: a data
region covering the program's declared registers (`ctrl + 1 + recSlots ≤ D`), then the ancilla,
record and measurement regions below `dim`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Zhou2025.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps)
open FormalRV.Audit.Zhou2025.Semantic (zhDefs zhTop)

/-- Every source gadget is closed over its formals and calls only forward, identity-placed and
at its arity. -/
theorem source_gadgets_ok : gadgetsOKB zhSourceGadgets = true := by
  qppm_kernel_rfl

/-- No source body uses a raw shift. -/
theorem source_shift_free :
    rawShiftFree zhSourceProgram = true ∧
      zhSourceGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  decide +kernel

/-- ★ **The source contract**, the premise of this module: every elaboration of the source program
at the parameter point meets `zhou2025`'s row. -/
def SourceContract (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (dim : Nat) : Prop :=
  ∀ Cs : BaseCom dim, GAt zhSourceGadgets aenv dim env 0 zhSourceProgram Cs →
    SemanticAt zhTop zhDefs (F + 6) c dim Cs

/-- The source contract from a row stated at the elaborated source, every fuel above `k`, as
GE2021's `rw_top_semantic` states its row. -/
theorem sourceContract_of_elab {F : Nat} {env venv : VarEnv} {aenv : ArrEnv} {c : Ctx} {dim k : Nat}
    (h : ∀ f, ∃ B : BaseCom dim,
      (elabAt zhSourceGadgets aenv (f + k) env zhSourceProgram).toBaseCom aenv dim venv 0 =
        some B ∧ SemanticAt zhTop zhDefs (F + 6) c dim B) :
    SourceContract F env aenv c dim :=
  fun _ hCs ↦ semanticAt_of_gAt h hCs

/-- ★★★ **The source program is admitted at every point meeting the row's `requires`**, from the
contracts, with the quantum width `ctrl + 1`. -/
theorem program_admitted (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hreq : SProp'.holds zhDefs (F + 6) c zhTop.requires) (D : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D) :
    ∀ R, dict zhSourceProgram = some R →
      AdmitL (AdmitCall zhSourceGadgets (SynthOK D aenv) D aenv (v "wExp" + v "wMul" + 9))
        (SynthOK D aenv) D aenv env 0 R := fun R hR ↦
  admit_of_contractsP (Admission.libKP (v "ctrl" + 1) D aenv (by omega)) _ env 0 R
    (Admission.main_admitted (v "ctrl" + 1) D aenv v env hargs (zh_req_of_requires F c v hv hreq)
      rfl hdata R hR)

/-- ★★★★★★★ **`Zhou2025.qppm` meets `zhou2025` at every parameter point meeting the row's
`requires`, given the source contract**, within the certified synthesis budget `Σ ctEps` of the
instantiated artifact's requests, with no admission or synthesis hypothesis. -/
theorem artifact_meets_spec_e2e
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hreq : SProp'.holds zhDefs (F + 6) c zhTop.requires)
    (hsrc : SourceContract F env aenv c (v "dim"))
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) zhArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        zhArtifact.prog = some actual ∧
      inst zhArtifact.gadgets aenv f env zhArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt zhTop zhDefs (F + 6) c (v "dim") D (pool ma mb (mb + r)) ε actual := by
  have hadm := program_admitted F env aenv c v hv hargs hreq D hdata
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen zhSourceGadgets L :=
    libCompiledW_raw false .autoOpen zhSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hE := CliffordT.ground_endpoint_ct_with false .autoOpen zhSourceGadgets L aenv (v "dim") D
    Bmax Rmax ab mb ma env zhSourceProgram T0 (gadgetsOK_of_b source_gadgets_ok) hlib hT0
    source_shift_free.1 hD hA hR hM _ hadm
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

/-- ★★★ **The artifact passes the located checker at every admitted, fitted point**, from the pins
and the admission of the source program; with `locatedGround_trace_eq` it makes every located
realisation of the artifact trace preserving.  No source contract is needed. -/
theorem artifact_checked
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hreq : SProp'.holds zhDefs (F + 6) c zhTop.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    groundOKB (ctPolicy aenv) zhArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      zhArtifact.prog = true := by
  have hadm := program_admitted F env aenv c v hv hargs hreq D hdata
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen zhSourceGadgets L :=
    libCompiledW_raw false .autoOpen zhSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  have h := groundOKB_of_admitted_with false .autoOpen zhSourceGadgets L aenv (v "dim") D Bmax Rmax
    ab mb ma env zhSourceProgram T0 hlib hT0 hD hA hR hM _ hadm f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at h
  exact h

#verify_clean source_gadgets_ok
#verify_clean source_shift_free
#verify_clean sourceContract_of_elab
#verify_clean program_admitted
#verify_clean artifact_meets_spec_e2e
#verify_clean artifact_checked

end FormalRV.Audit.Zhou2025.Compilation
