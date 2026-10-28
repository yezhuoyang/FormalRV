import FormalRV.Compile.Passes.Select.SelectLayout
import FormalRV.Verifier.ProofGate

/-!
# The point check of the single layout, in the program body (global mode)

`SelectLayout.inFam_single` is the per-point obligation `InFamilies` of the single layout for a
gadget body (mode `placed fam`).  A program body is selected in mode `global` with the chooser
`fun _ _ ↦ some fam`; there every wire also maps to the one family, so the check passes too:
`inFam_single_global`.  Beside `SelectLayout`, which it does not change.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.Symbolic (NExpr)

/-- In the one family every point check passes, in any mode whose factors all map to it. -/
theorem inFamBody_single_of (fam : String) (k dc : Nat) (sel : Chooser) (π : Mode)
    (hπ : ∀ bs w, famOf (singleLayout fam k dc) sel π bs w = some ⟨fam, k, .lit 0, .lit dc⟩)
    (callOK : VContext → String → List GExpr → GExpr → Prop)
    (hcall : ∀ vctx g args δ, callOK vctx g args δ) :
    ∀ (p : QParamPPMAST) (bs : Binders) (δ : GExpr) (vctx : VContext),
      InFamBody (singleLayout fam k dc) sel (singlePoint fam k dc) dc callOK π bs δ vctx p := by
  intro p
  induction p with
  | app a b iha ihb => intro bs δ vctx; exact And.intro (iha bs δ vctx) (ihb bs δ vctx)
  | forRange v lo hi b ih => intro bs δ vctx i _; exact ih _ _ _
  | forRangeDown v hi b ih => intro bs δ vctx i _; exact ih _ _ _
  | ite pr a b iha ihb =>
      intro bs δ vctx; simp only [InFamBody]
      split
      · exact iha bs δ vctx
      · exact ihb bs δ vctx
  | cond s b ih => intro bs δ vctx; exact ih bs δ vctx
  | condNot s b ih => intro bs δ vctx; exact ih bs δ vctx
  | embed e b ih => intro bs δ vctx; exact ih bs _ vctx
  | call g args m => intro bs δ vctx; exact hcall _ _ _ _
  | measP ps d | frameP ps | ppmRot _ ps _ _ _ _ _ _ =>
      intro bs δ vctx f _ _ fr hfr
      rw [hπ] at hfr
      cases hfr
      exact ⟨⟨fam, k, 0, dc⟩, by simp [PLayout.lookup, singlePoint], rfl,
        by simp [VContext.eval, NExpr.eval], fun hd ↦ ⟨Nat.zero_le _, hd⟩⟩
  | nop | prepMagic _ _ | gate _ | rot _ | meas _ _ | frameC _ | parityC _ _ _ _ _
  | prepAutoCcz _ =>
      intro _ _ _; trivial
  | forRangeH _ _ _ _ _ => intro _ _ _; trivial

/-- **The point check of the single layout holds in the program body**: the compiler chooses the
one family for every wire, and every gadget is placed in it. -/
theorem inFam_single_global (fam : String) (k dc : Nat) (gs : PPMGadgetEnv) :
    ∀ (n : Nat) (p : QParamPPMAST) (bs : Binders) (δ : GExpr) (vctx : VContext),
      InFamilies (singleLayout fam k dc) (fun _ _ ↦ some fam) (singlePoint fam k dc) dc
        (singleModes fam) gs n .global bs δ vctx p := by
  intro n
  cases n with
  | zero =>
      intro p bs δ vctx
      exact inFamBody_single_of fam k dc _ _ (famOf_single_global fam k dc)
        (InFamCall (singleLayout fam k dc) (fun _ _ ↦ some fam) (singlePoint fam k dc) dc
          (singleModes fam) gs 0) (fun _ _ _ _ ↦ trivial) p bs δ vctx
  | succ n =>
      intro p bs δ vctx
      exact inFamBody_single_of fam k dc _ _ (famOf_single_global fam k dc)
        (InFamCall (singleLayout fam k dc) (fun _ _ ↦ some fam) (singlePoint fam k dc) dc
          (singleModes fam) gs (n + 1))
        (fun _ _ _ _ pg _ _ ↦ inFam_single fam k dc (fun _ _ ↦ some fam) gs n pg.body [] _ _)
        p bs δ vctx

end FormalRV.Compile.Passes.Select

#verify_clean FormalRV.Compile.Passes.Select.inFam_single_global
