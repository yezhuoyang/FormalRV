import FormalRV.Audit.AliceBob.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Audit.AliceBob.Semantic.Admission.Library
import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactMeansSource

/-!
# `AliceBob.qppm` means `AliceBob.prog`

This module follows Gidney2025's `Compilation/ArtifactMeansSource`. It composes the pass chain's
endpoint under the Clifford+T policy, with `S-ACCX` and `S-ACCX-OPEN`
(`ground_endpoint_ct_with false .autoOpen`), with the pins of `ArtifactIsTheCompilation`. At every
parameter point where the source is admitted, the artifact on disk, read by `groundDenote`, is an
observable capsule of the source program's channel within `2·10⁻⁹` per synthesis request, up to
junk on fresh resources.

* `gadgets_are_the_rows`, `program_is_the_row`: the source parsed for the pins is the gadget table
  `abGadgets` and the program `abProgC` of the source rows, by `rfl`.
* `source_gadgets_ok`, `source_shift_free`: every call of the library is well formed, no gadget
  captures a global, and no source body uses a raw shift (`Admission/Library.ab_gadgets_ok`,
  `ab_shift_free`).
* `ab_pins`: Gidney2025's `ArtifactPins` for this artifact and its source, so that every theorem
  of that audit stated over pins applies.
* `artifact_means_source`: the artifact's channel is an observable capsule of the source's.

This is a statement about the compiler. The source row turns it into a statement about the
specification in `ArtifactMeetsSpec`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ct_budget_le ground_endpoint_ct)
open FormalRV.Audit.Gidney2025.Compilation (ArtifactPins)
open FormalRV.Audit.AliceBob.Semantic (abGadgets)
open FormalRV.Audit.AliceBob.Semantic.Top (abProgC)
open FormalRV.Audit.AliceBob.Semantic.Admission (ab_gadgets_ok ab_shift_free)

/-- The gadget table of the source rows is the source the pins compile. -/
theorem gadgets_are_the_rows : abGadgets = abSourceGadgets := rfl

/-- The program of the source rows is the source the pins compile. -/
theorem program_is_the_row : abProgC = abSourceProgram := rfl

/-- Every call of the library is well formed, and no gadget captures a global. -/
theorem source_gadgets_ok : gadgetsOKB abSourceGadgets = true := by
  rw [← gadgets_are_the_rows]
  exact ab_gadgets_ok

/-- No source body uses a raw shift. -/
theorem source_shift_free :
    rawShiftFree abSourceProgram = true ∧
      abSourceGadgets.all (fun d ↦ rawShiftFree d.body) = true := by
  rw [← gadgets_are_the_rows, ← program_is_the_row]
  exact ab_shift_free

/-- `AliceBob.qppm`'s pins -/
theorem ab_pins : ArtifactPins abSourceGadgets abSourceProgram abArtifact :=
  ⟨gadgets_are_the_compilation, program_is_the_compilation, source_gadgets_ok, source_shift_free⟩

/-- **`AliceBob.qppm` means its source**, at every parameter point where the source is
admitted: the footprint is computed at some fuel, and whenever it fits the layout, the artifact's
channel is an observable capsule of the source's within `2·10⁻⁹` per synthesis request. -/
theorem artifact_means_source (aenv : ArrEnv) (env : VarEnv) (dim D Bmax Rmax ab mb ma n : Nat)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim)
    (hadm : (dict abSourceProgram).map (fun R ↦ admitLB D aenv
      (admitCallB abSourceGadgets D aenv (synthOKB D aenv) n) (synthOKB D aenv) env 0 R) =
        some true) :
    (∃ f F' sites r, groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual Cs : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) abArtifact.gadgets f F' aenv dim ab mb ma env
        abArtifact.prog = some actual ∧
      inst abArtifact.gadgets aenv f env abArtifact.prog = some Gp ∧
      ε ≤ 2 / 10 ^ 9 * countAll Gp ∧
      GAt abSourceGadgets aenv dim env 0 abSourceProgram Cs ∧
      OCapsule dim D ma mb (mb + r) actual (c_eval Cs) ε := by
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen abSourceGadgets L :=
    libCompiledW_raw false .autoOpen abSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hadm' : ∀ R, dict abSourceProgram = some R →
      AdmitL (AdmitCall abSourceGadgets (SynthOK D aenv) D aenv n) (SynthOK D aenv) D aenv env
        0 R := by
    intro R hR
    have h := hadm
    rw [hR, Option.map_some, Option.some.injEq] at h
    exact admit_of_b abSourceGadgets n env 0 R h
  have hE := CliffordT.ground_endpoint_ct_with false .autoOpen abSourceGadgets L aenv dim D Bmax
    Rmax ab mb ma env
    abSourceProgram T0 (gadgetsOK_of_b source_gadgets_ok) hlib hT0 source_shift_free.1 hD hA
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

#verify_clean gadgets_are_the_rows
#verify_clean program_is_the_row
#verify_clean source_gadgets_ok
#verify_clean source_shift_free
#verify_clean ab_pins
#verify_clean artifact_means_source

end FormalRV.Audit.AliceBob.Compilation
