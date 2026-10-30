import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwFinal
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.Maj
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Names
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.Row

/-!
# `GE2021.qppm` meets the `ge2021Ideal` specification

The pass chain's endpoint with `S-ACCX` and `S-ACCX-OPEN`
(`ground_endpoint_synth_with false .autoOpen`) composed with
the source's proved row (`GERunway.rw_top_semantic`) by specification transport (`endpoint_spec`).

At every parameter point meeting the row's `requires`, the artifact on disk, read by
`groundDenote` under a certified synthesis policy, meets the approximate contract
`ApproxSemanticAt`: its output is within `ε ≤ Σ eps` (over the instantiated artifact's synthesis
requests), for every observable on the data, of a state meeting the row's `ensures` and
`outcomes`.

Two hypotheses remain per parameter point, and both are computations:

- the admission check (`admitLB`: run checks, measurement and record ranges);
- the footprint check (`groundFit`: ancilla sites and records within the layout).

At the valid point of `Validation/TableContractRegression` (`bits = 28`, `N = 437`, the one-piece
runway point with `cm = 20` and 10013 data wires), the admission check and the footprint are not
computed for the runway program. A symbolic admission proof would discharge the two checks at every
point.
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

/-- Every source gadget is closed over its formals and calls only forward, identity-placed and
at its arity. -/
theorem source_gadgets_ok : gadgetsOKB geSourceGadgets = true := by
  qppm_kernel_rfl

/-- No source body uses a raw shift. -/
theorem source_shift_free :
    rawShiftFree geSourceProgram = true ∧
      geSourceGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  decide +kernel

theorem gadgets_are_the_rows : FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets = geSourceGadgets := rfl

theorem program_is_the_row : GEFullStatePilot.newProg = geSourceProgram := rfl

/-- **`GE2021.qppm` meets `ge2021Ideal`**, within the synthesis budget of its
instantiation, at every parameter point meeting the row's `requires` where admission and the
footprint check pass. -/
theorem artifact_meets_spec
    (policy : Synthesis.Policy) (eps : Synthesis.Request → ℝ)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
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
    (D Bmax Rmax ab mb ma n : Nat)
    (hcert : ∀ genv, SynthCert genv aenv (v "dim") D Bmax Rmax policy eps)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (hadm : (dict geSourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB geSourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true)
    (f F' sites r : Nat)
    (hfit : groundFit policy geArtifact.gadgets f F' aenv ab mb ma env geArtifact.prog =
      some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    ∃ (actual : BaseCom (v "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy geArtifact.gadgets f F' aenv (v "dim") ab mb ma env geArtifact.prog =
        some actual ∧
      inst geArtifact.gadgets aenv f env geArtifact.prog = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxSemanticAt GEFullStatePilot.newTop GEFullStatePilot.newDefs (F + 6) c (v "dim") D
        (pool ma mb (mb + r)) ε actual := by
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen geSourceGadgets L :=
    libCompiledW_raw false .autoOpen geSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hadm' : ∀ R, dict geSourceProgram = some R →
      AdmitL (AdmitCall geSourceGadgets (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env 0
        R := by
    intro R hR
    have h := hadm
    rw [hR, Option.map_some, Option.some.injEq] at h
    exact admit_of_b geSourceGadgets n env 0 R h
  have hE := ground_endpoint_synth_with false .autoOpen geSourceGadgets policy eps L aenv (v "dim") D
    Bmax Rmax ab mb ma env geSourceProgram T0 (hcert L) (gadgetsOK_of_b source_gadgets_ok) hlib hT0
    source_shift_free.1 hpol hD hA hR hM n hadm'
  have hsrc : ∀ Cs : BaseCom (v "dim"), GAt geSourceGadgets aenv (v "dim") env 0 geSourceProgram Cs →
      SemanticAt GEFullStatePilot.newTop GEFullStatePilot.newDefs (F + 6) c (v "dim") Cs := by
    intro Cs hCs
    refine semanticAt_of_gAt (k := 6 * (v "wExp" + v "wMul") + 50) (reader := venv)
      (fun f ↦ ?_) hCs
    have h := GERunway.rw_top_semantic F f env venv aenv c v T tb hv hargs hrecord hTT hTB
      hT hB hreq
    rwa [gadgets_are_the_rows, program_is_the_row] at h
  have hfit' : groundFit policy (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    endpoint_spec hE hsrc f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at hden hinst
  exact ⟨actual, ε, Gp, hden, hinst, hε, happ⟩

#verify_clean artifact_meets_spec

end FormalRV.Audit.GidneyEkera2021.Compilation
