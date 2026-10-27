import FormalRV.Audit.CainXu2026.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Audit.CainXu2026.Semantic.FullState.Top.Semantic
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Descent.Passes.Ground.GroundAdmit

/-!
# `CainXu2026.qppm` meets the `cainxu2026` specification

The pass chain's endpoint (`ground_endpoint_synth_with`, with `S-CCX` and `S-CCX-OPEN`) composed with the source's proved row
(`CxTop.cx_top_semantic`) by specification transport (`endpoint_spec`).

At every parameter point meeting the row's `requires`, the artifact on disk, read by
`groundDenote` under a certified synthesis policy, meets the approximate contract
`ApproxSemanticAt`: its output is within `ε ≤ Σ eps` (over the instantiated artifact's synthesis
requests), for every observable on the data, of a state meeting the row's `ensures` and
`outcomes`.

Two hypotheses remain per parameter point, and both are computations:

- the admission check (`admitLB`: run checks, measurement and record ranges);
- the footprint check (`groundFit`: ancilla sites and records within the layout).

Admission and the source's register discipline pass by evaluation at a point derived from GE2021's
valid `TableContractRegression` point (`bits = 28`, `N = 437`, 5910 data wires; 2026-09-26).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

/-- Every source gadget is closed over its formals and calls only forward, identity-placed and
at its arity. -/
theorem source_gadgets_ok : gadgetsOKB cxSourceGadgets = true := by
  qppm_kernel_rfl

/-- No source body uses a raw shift. -/
theorem source_shift_free :
    rawShiftFree cxSourceProgram = true ∧
      cxSourceGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  decide +kernel

theorem gadgets_are_the_rows : FormalRV.Audit.CainXu2026.SemanticProof.cxGadgets = cxSourceGadgets := rfl

theorem program_is_the_row : FormalRV.Audit.CainXu2026.CxTop.cxNewProg = cxSourceProgram := rfl

/-- **`CainXu2026.qppm` meets `cainxu2026`**, within the synthesis budget of its
instantiation, at every parameter point meeting the row's `requires` where admission and the
footprint check pass. -/
theorem artifact_meets_spec
    (policy : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, FormalRV.Audit.CainXu2026.CxTop.sTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c FormalRV.Audit.CainXu2026.CxTop.sTop.requires)
    (D Bmax Rmax ab mb ma n : Nat)
    (hcert : ∀ genv, SynthCert genv aenv (v "dim") D Bmax Rmax policy eps)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (hadm : (dict cxSourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB cxSourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit policy cxArtifact.gadgets f F' aenv ab mb ma env cxArtifact.prog =
      some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env cxArtifact.prog =
        some actual ∧
      inst cxArtifact.gadgets aenv f env cxArtifact.prog = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt FormalRV.Audit.CainXu2026.CxTop.sTop FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c (v "dim") D
        (pool ma mb (mb + r)) ε actual := by
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .plainOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .plainOpen cxSourceGadgets L :=
    libCompiledW_raw false .plainOpen cxSourceGadgets L hL (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hadm' : ∀ R, dict cxSourceProgram = some R →
      AdmitL (AdmitCall cxSourceGadgets (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env 0
        R := by
    intro R hR
    have h := hadm
    rw [hR, Option.map_some, Option.some.injEq] at h
    exact admit_of_b cxSourceGadgets n env 0 R h
  have hE := ground_endpoint_synth_with false .plainOpen cxSourceGadgets policy eps L aenv (v "dim") D Bmax Rmax ab mb
    ma env cxSourceProgram T0 (hcert L) (gadgetsOK_of_b source_gadgets_ok) hlib hT0
    source_shift_free.1 hpol hD hA hR hM n hadm'
  have hsrc : ∀ Cs : BaseCom (v "dim"), GAt cxSourceGadgets aenv (v "dim") env 0 cxSourceProgram Cs →
      SemanticAt FormalRV.Audit.CainXu2026.CxTop.sTop FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c (v "dim") Cs := by
    intro Cs hCs
    refine semanticAt_of_gAt (k := 6 * (v "wExp" + v "wMul") + 48) (reader := venv)
      (fun f ↦ ?_) hCs
    have h := FormalRV.Audit.CainXu2026.CxTop.cx_top_semantic F f env venv aenv c v T tb hv hargs hrecord hTT hTB
      hT hB hreq
    rwa [gadgets_are_the_rows, program_is_the_row] at h
  have hfit' : groundFit policy (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    endpoint_spec hE hsrc f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at hden hinst
  exact ⟨actual, ε, Gp, hden, hinst, hε, happ⟩

#verify_clean artifact_meets_spec

end FormalRV.Audit.CainXu2026.Compilation
