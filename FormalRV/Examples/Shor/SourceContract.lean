import FormalRV.Descent.Passes.P2bContract.Check
import FormalRV.Examples.Shor.GroundEndpoint

/-!
# `Shor.qppm` against `Shor.prog` as written, at the witness point

`shor_artifact_means_elaborated` relates the artifact to the control-ELIMINATED unit.  With
`ctrlElim_sound` it reaches the source with its `ctrl` nodes: the source executes, and on every
input state that is `|0⟩` on the four wires P2b adds (`Wadd = [21, 22, 19, 20]`: the copy and
scratch wires of the `modMulMCP` and `modMulInPlace` windows) the source channel is the
eliminated program's channel, so the artifact's observable capsule bound holds against the
source channel on those inputs.

The slot conditions and the facts about the source's wires are checked by the kernel
(`prog_checked`, `src_wires`), with no `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Shor.SourceContract

open FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM
open FormalRV.Descent.Passes FormalRV.Descent.CtrlGadget FormalRV.Descent.Passes.P2b
open FormalRV.Audit.Vanilla.CtrlDescend (shSlots shAnc)
open FormalRV.QParamSpecPPM.Junk (CleanOn)
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open scoped ComplexOrder
open FormalRV.Examples.Shor.Compilation (sourceGadgets sourceProgram elaborated witness artifact
  ctrlElim_accepts shor_artifact_means_elaborated gadgets_ok badSlots clashSlots)

/-- The wires P2b adds on `Shor.prog` at the witness (`sites_at_witness`): window copies 21, 19 and
window scratches 22, 20.  The program-level scratch 23 is never used (no `CCX` sits directly under
a program-level control) and is not required clean. -/
def Wadd : List Nat := [21, 22, 19, 20]

/-- The source library's table of transitive globals (`gadgetsOKB`'s witness). -/
def S0 : String → List String := globalsT sourceGadgets (sourceGadgets.length + 1)

theorem noCapture_of_b {gs : GadgetEnv} (h : gadgetsOKB gs = true) :
    (∀ n d, gs.find n = some d → callOK gs d.body = true) ∧ NoCapture gs (globalsT gs (gs.length + 1)) := by
  have hd : ∀ n d, gs.find n = some d → d ∈ gs ∧ d.name = n := fun n d hd ↦
    ⟨List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩
  simp only [gadgetsOKB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, Bool.not_eq_true', decide_eq_true_eq] at h
  refine ⟨fun n d hn ↦ (h d (hd n d hn).1).1.1, fun n d hn ↦ ?_⟩
  obtain ⟨hmem, rfl⟩ := hd n d hn
  obtain ⟨⟨_, hfv⟩, hcal⟩ := h d hmem
  refine ⟨fun x hx hxp ↦ ?_, fun m hm x hx ↦ ?_⟩
  · rcases hfv x hx with h1 | h1
    · exact absurd h1 hxp
    · exact h1
  · obtain ⟨h1, h2⟩ := hcal m hm x hx
    refine ⟨h1, fun hp ↦ ?_⟩
    simp_all

/-- The source library is closed and `callOK`. -/
theorem src_gadgets_ok : gadgetsOKB sourceGadgets = true := by
  qppm_kernel_rfl

/-- Every call of the source program is a forward identity call at its arity. -/
theorem src_callOK : callOK sourceGadgets sourceProgram = true := by
  qppm_kernel_rfl

/-- ★★ **The slot conditions of P2b on `Shor.prog` at the witness**: every control site's control
below 27 and outside `Wadd`, every window's copy wire in the current clean set, every `CCX`
scratch clean, every twin present and equal to `ctrlOneG` of its callee, the twin formals fresh,
and each controlled body's execution well typed and off its control and `Wadd`. -/
theorem prog_checked :
    progOKB shSlots sourceGadgets elaborated.1 S0 [] 27 shAnc Wadd 100 100 100 witness 0
      sourceProgram = true := by
  qppm_kernel_rfl

/-- ★ The source program names none of the added wires. -/
theorem src_wires :
    (srcChk sourceGadgets [] 27 100 witness 0 sourceProgram).map
      (fun r ↦ Wadd.all (fun w ↦ !r.1.contains w)) = some true := by
  qppm_kernel_rfl

/-- Anti-vacuity: the check refuses the two bad tables of `ArtifactIsTheCompilation`. -/
theorem bad_tables_refused :
    progOKB badSlots sourceGadgets elaborated.1 S0 [] 27 shAnc Wadd 100 100 100 witness 0
        sourceProgram = false ∧
      progOKB clashSlots sourceGadgets elaborated.1 S0 [] 27 shAnc Wadd 100 100 100 witness 0
        sourceProgram = false := by
  constructor <;> qppm_kernel_rfl

/-- Anti-vacuity: dropping the outer window's copy wire from `Wadd` fails the check. -/
theorem smaller_W_refused :
    progOKB shSlots sourceGadgets elaborated.1 S0 [] 27 shAnc [22, 19, 20] 100 100 100 witness 0
      sourceProgram = false := by
  qppm_kernel_rfl

/-- Finding: the outer window's scratch wire 22 need not be clean.  No `CCX` runs in the
`modMulMCP` twin's own frame (every Toffoli of it sits inside the `modMulInPlace` window, whose
scratch is 20), so the check passes without it. -/
theorem outer_scratch_unused :
    progOKB shSlots sourceGadgets elaborated.1 S0 [] 27 shAnc [21, 19, 20] 100 100 100 witness 0
      sourceProgram = true := by
  qppm_kernel_rfl

/-- ★★★★ **P2b on `Shor.prog`, at the witness**: every execution of the control-eliminated program
has an execution of the source as written, with the same channel on every state clean on `Wadd`. -/
theorem shor_ctrlElim_sound (dim : Nat) (hdim : 27 ≤ dim) {P : BaseCom dim}
    (hP : GAt elaborated.1 [] dim witness 0 elaborated.2 P) :
    ∃ C, GAt sourceGadgets [] dim witness 0 sourceProgram C ∧
      ∀ ρ, Clean Wadd ρ → c_eval P ρ = c_eval C ρ := by
  have hsrc : GadgetsOK sourceGadgets := gadgetsOK_of_b src_gadgets_ok
  obtain ⟨hok, hS⟩ := noCapture_of_b src_gadgets_ok
  have hW : ∀ w ∈ Wadd, w < dim := by
    intro w hw; simp only [Wadd, List.mem_cons, List.not_mem_nil, or_false] at hw; omega
  have hprog := progOK_of_b (slots := shSlots) (gs' := elaborated.1) (S := S0) (anc := shAnc)
    (W := Wadd) hsrc hdim 100 witness 0 sourceProgram src_callOK prog_checked
  have hu : ctrlElim shSlots shAnc (sourceGadgets, sourceProgram) = some (elaborated.1, elaborated.2) :=
    ctrlElim_accepts
  obtain ⟨C, hC, hrel⟩ := ctrlElim_sound hu hok hS (gadgetsOK_of_b gadgets_ok) hW src_callOK hprog hP
  refine ⟨C, hC, hrel ?_⟩
  cases hs : srcChk sourceGadgets [] 27 100 witness 0 sourceProgram with
  | none => have := src_wires; rw [hs] at this; cases this
  | some r =>
    obtain ⟨ws, cf⟩ := r
    have h := src_wires
    rw [hs, Option.map_some, Option.some.injEq] at h
    exact noTouch_of_b hsrc hdim src_callOK hs h C hC

/-- ★★★★★ **`Shor.qppm` at the witness means `Shor.prog` as written, on inputs clean on the added
wires.**  For the compiled library `L` and body `T` whose printed forms are the artifact: whenever
the footprint fits, the artifact's channel `actual`, the control-eliminated source's channel `Cs`
and the source's channel `C` (with its `ctrl` nodes) satisfy the observable capsule against `Cs`,
`Cs = C` on every state clean on `Wadd`, and hence, on every state clean on the ancilla pool and on
`Wadd`, every data observable's expectation under `actual` is within `ε` of its expectation under
the source as written. -/
theorem shor_artifact_means_source (dim Bmax Rmax ab mb ma : Nat)
    (hD : 27 ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    ∃ (L : PPMGadgetEnv) (T : QParamPPMAST),
      artifact.gadgets = printedLib L ∧ artifact.prog = printed T ∧
      (∃ f F b r, groundFit Synthesis.truncate (printedLib L) f F [] ab mb ma witness (printed T) =
        some (b, r)) ∧
      ∀ f F b r, groundFit Synthesis.truncate (printedLib L) f F [] ab mb ma witness (printed T) =
          some (b, r) → b ≤ Bmax → r ≤ Rmax →
        ∃ (actual Cs C : BaseCom dim) (ε : ℝ),
          groundDenote Synthesis.truncate (printedLib L) f F [] dim ab mb ma witness (printed T) =
            some actual ∧
          GAt elaborated.1 [] dim witness 0 elaborated.2 Cs ∧
          GAt sourceGadgets [] dim witness 0 sourceProgram C ∧
          OCapsule dim 27 ma mb (mb + r) actual (c_eval Cs) ε ∧
          (∀ ρ, Clean Wadd ρ → c_eval Cs ρ = c_eval C ρ) ∧
          ∀ ρ, CleanOn dim (pool ma mb (mb + r)) ρ → Clean Wadd ρ → ρ.PosSemidef →
            ∀ O : Square dim, DObs 27 O →
              ‖(O * (c_eval actual ρ - c_eval C ρ)).trace‖ ≤ ε * ρ.trace.re := by
  obtain ⟨L, T, hG, hP, hend⟩ := shor_artifact_means_elaborated dim Bmax Rmax ab mb ma hD hA hR hM
  refine ⟨L, T, hG, hP, hend.1, fun f F b r hfit hb hr ↦ ?_⟩
  obtain ⟨actual, Cs, ε, Gp, hden, -, -, hCs, hcap⟩ := hend.2 f F b r hfit hb hr
  obtain ⟨C, hC, hrel⟩ := shor_ctrlElim_sound dim (by omega) hCs
  refine ⟨actual, Cs, C, ε, hden, hCs, hC, hcap, hrel, fun ρ hcl hW hpsd O hO ↦ ?_⟩
  rw [← hrel ρ hW]
  exact hcap.lowering ρ hcl hpsd O hO

end FormalRV.Examples.Shor.SourceContract

#verify_clean FormalRV.Examples.Shor.SourceContract.prog_checked
#verify_clean FormalRV.Examples.Shor.SourceContract.src_wires
#verify_clean FormalRV.Examples.Shor.SourceContract.bad_tables_refused
#verify_clean FormalRV.Examples.Shor.SourceContract.smaller_W_refused
#verify_clean FormalRV.Examples.Shor.SourceContract.outer_scratch_unused
#verify_clean FormalRV.Examples.Shor.SourceContract.shor_ctrlElim_sound
#verify_clean FormalRV.Examples.Shor.SourceContract.shor_artifact_means_source
#verify_clean FormalRV.Descent.Passes.P2bContract.body_rel
#verify_clean FormalRV.Descent.Passes.P2bContract.prog_rel
#verify_clean FormalRV.Descent.Passes.P2bContract.ctrlElim_sound
#verify_clean FormalRV.Descent.Passes.P2bContract.srcChk_sound
#verify_clean FormalRV.Descent.Passes.P2bContract.progOK_of_b
#verify_clean FormalRV.Descent.Passes.P2bContract.window_agree
#verify_clean FormalRV.Descent.Passes.P2bContract.toffoli3_agree
#verify_clean FormalRV.Descent.Passes.P2bContract.ctrlH_frame
