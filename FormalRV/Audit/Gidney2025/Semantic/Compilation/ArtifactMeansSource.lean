import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint
import FormalRV.Descent.Passes.CczLeaf.CliffordT
import FormalRV.Descent.Passes.Ground.GroundAdmit

/-!
# `Gidney2025.qppm` means `Gidney2025.prog`

The pass chain's endpoint under the Clifford+T policy, with `S-ACCX` and `S-ACCX-OPEN`
(`ground_endpoint_ct_with false .autoOpen`), composed with the pins (`ArtifactIsTheCompilation`).  At every parameter point where the source is admitted, the
artifact on disk, read by `groundDenote`, is an observable capsule of the source program's
channel within `2·10⁻⁹` per synthesis request, up to junk on fresh resources.

Six of the library's gadgets read program parameters as globals.  The chain's library condition
`GadgetsOK` asks that no caller binds, as a formal, a name its callees read as a global
(`NoCapture`); the kernel checks it here with the computed table of transitive globals
(`source_gadgets_ok`).

This is a statement about the compiler: the artifact means its source.  The source row that would
turn it into a statement about the specification is open in this audit (see the semantic index).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ct_budget_le ground_endpoint_ct)

/-- Every call of the library is well formed, and no gadget captures a global. -/
theorem source_gadgets_ok : gadgetsOKB g25SourceGadgets = true := by
  qppm_kernel_rfl

/-- No source body uses a raw shift. -/
theorem source_shift_free :
    rawShiftFree g25SourceProgram = true ∧
      g25SourceGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  decide +kernel

/-- ★ What the transport reads of an artifact `A` and its source (gadgets `SG`, program `SP`): the
artifact is the pass chain's compilation of the source, the library is well formed with no
captured global, and no source body uses a raw shift. -/
structure ArtifactPins (SG : GadgetEnv) (SP : Circ) (A : QppmFile) : Prop where
  gadgets : compileGadgetsW false .autoOpen SG = some A.gadgets
  prog : (compileKW false .autoOpen SP).map printed = some A.prog
  ok : gadgetsOKB SG = true
  shift : rawShiftFree SP = true ∧ SG.all (fun d ↦ rawShiftFree d.body) = true

/-- `Gidney2025.qppm`'s pins -/
theorem g25_pins : ArtifactPins g25SourceGadgets g25SourceProgram g25Artifact :=
  ⟨gadgets_are_the_compilation, program_is_the_compilation, source_gadgets_ok, source_shift_free⟩

/-- ★★★★★★ **`Gidney2025.qppm` means its source**, at every parameter point where the source
is admitted: the footprint is computed at some fuel, and whenever it fits the layout, the
artifact's channel is an observable capsule of the source's within `2·10⁻⁹` per synthesis
request. -/
theorem artifact_means_source (aenv : ArrEnv) (env : VarEnv) (dim D Bmax Rmax ab mb ma n : Nat)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hadm : (dict g25SourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB g25SourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true) :
    (∃ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual Cs : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) g25Artifact.gadgets f F' aenv dim ab mb ma env
        g25Artifact.prog = some actual ∧
      inst g25Artifact.gadgets aenv f env g25Artifact.prog = some Gp ∧
      ε ≤ 2 / 10 ^ 9 * countAll Gp ∧
      GAt g25SourceGadgets aenv dim env 0 g25SourceProgram Cs ∧
      OCapsule dim D ma mb (mb + r) actual (c_eval Cs) ε := by
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen g25SourceGadgets L :=
    libCompiledW_raw false .autoOpen g25SourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hadm' : ∀ R, dict g25SourceProgram = some R →
      AdmitL (AdmitCall g25SourceGadgets (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env
        0 R := by
    intro R hR
    have h := hadm
    rw [hR, Option.map_some, Option.some.injEq] at h
    exact admit_of_b g25SourceGadgets n env 0 R h
  have hE := CliffordT.ground_endpoint_ct_with false .autoOpen g25SourceGadgets L aenv dim D Bmax
    Rmax ab mb ma env
    g25SourceProgram T0 (gadgetsOK_of_b source_gadgets_ok) hlib hT0 source_shift_free.1 hD hA
    hR hM n hadm'
  refine ⟨?_, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  · obtain ⟨f, F', sites, r, h⟩ := hE.1
    rw [hLp, hTp] at h
    exact ⟨f, F', sites, r, h⟩
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  obtain ⟨actual, Cs, ε, Gp, hden, hinst, hε, hs, hcap⟩ := hE.2 f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at hden hinst
  exact ⟨actual, Cs, ε, Gp, hden, hinst, hε.trans (ct_budget_le _ _ _ _ _ _ hinst), hs, hcap⟩

#verify_clean artifact_means_source

end FormalRV.Audit.Gidney2025.Compilation
