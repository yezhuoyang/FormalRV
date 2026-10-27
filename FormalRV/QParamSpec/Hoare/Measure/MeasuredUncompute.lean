import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure
import FormalRV.QParamSpec.Hoare.Frame.UnitaryFrame
import FormalRV.QParamSpec.Basis.BasisAct
import FormalRV.Examples.Lookup.SegCohGeneric

/-!
# Coherent release with a distinct measurement record

This is the existing H / record write / conditional phase-and-X command sequence.
Its pair action exposes the exact phase cancellation needed by measured unlookup.
It reuses the gate and measurement channel proofs; no new channel is postulated.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.QParamSpec.BasisTransport

private theorem xConj_eval (dim w : Nat) (ρ : DensityMat dim) :
    xConj dim w ρ = c_eval (Com.embedU (BaseUCom.X w)) ρ := by
  simp only [xConj, c_eval, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]

private theorem supported_add (dim : Nat) (cells : List (Nat × Bool))
    (ρ σ : DensityMat dim) (hρ : satCells dim cells ρ) (hσ : satCells dim cells σ) :
    satCells dim cells (ρ + σ) := by
  unfold satCells at hρ hσ ⊢
  rw [Matrix.mul_add, Matrix.add_mul, hρ, hσ]

/-- Independent records preserve every supported cell outside their wire list. -/
theorem mix_preserves_cells (dim : Nat) (cells : List (Nat × Bool)) (ws : List Nat)
    (hfresh : ∀ w ∈ ws, ∀ p ∈ cells, w ≠ p.1)
    (ρ : DensityMat dim) (hρ : satCells dim cells ρ) :
    satCells dim cells (mix dim ws ρ) := by
  induction ws with
  | nil => simpa only [mix_nil] using hρ
  | cons w ws ih =>
      have ht := ih (fun v hv p hp => hfresh v (List.mem_cons_of_mem w hv) p hp)
      rw [mix_cons]
      apply supported_add dim cells _ _ ht
      rw [xConj_eval]
      apply frame_embedU (BaseUCom.X w) cells ?_ _ ht
      intro p hp
      change p.1 ≠ w
      exact Ne.symm (hfresh w (List.mem_cons_self ..) p hp)

/-- The existing record-flip conjugation transports both labels of a coherent pair. -/
theorem xConj_outerOf (dim w : Nat) (hw : w < dim) (f g : Nat → Bool) :
    xConj dim w (outerOf dim f g) =
      outerOf dim (update f w (!f w)) (update g w (!g w)) := by
  have h := embedU_X_pair dim w hw f g
  simpa only [c_eval, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose, one_smul,
    xConj] using h

/-- Two fair branches at a fresh record are exactly the existing single-record
mixture. This identity retains all off-diagonal entries of the data state. -/
theorem fresh_record_pair_mix (dim r : Nat) (hr : r < dim)
    (f g : Nat → Bool) (hfr : f r = false) (hgr : g r = false) :
    (1 / 2 : ℂ) • outerOf dim (update f r false) (update g r false) +
      (1 / 2 : ℂ) • outerOf dim (update f r true) (update g r true) =
      (1 / 2 : ℂ) • mix dim [r] (outerOf dim f g) := by
  rw [mix_cons, mix_nil, smul_add, xConj_outerOf dim r hr]
  have hf0 : update f r false = f := by simpa only [hfr] using update_self f r
  have hg0 : update g r false = g := by simpa only [hgr] using update_self g r
  rw [hf0, hg0, hfr, hgr, Bool.not_false]

/-- Record-flip conjugation transports an arbitrary coherent finite family. -/
theorem xConj_superOf {ι : Type} (dim q : Nat) (hq : q < dim)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) :
    xConj dim q (superOf dim S α F) =
      superOf dim S α (fun x => update (F x) q (!(F x q))) := by
  have h := superOf_transport (BasisAct.X dim q hq) S α F
  simpa only [xConj, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose, one_mul] using h

/-- Purely linear record transport: a proved family channel extends through old
record flips when its actual input predicate and data action commute with those flips. -/
theorem family_channel_mix {ι : Type} (dim : Nat) (C : BaseCom dim)
    (P : ι → (Nat → Bool) → Prop) (π : (Nat → Bool) → Nat → Bool)
    (z : ℂ) (fresh old : List Nat) (S : Finset ι) (α : ι → ℂ)
    (hstep : ∀ F : ι → Nat → Bool, (∀ x ∈ S, P x (F x)) →
      c_eval C (superOf dim S α F) = z • mix dim fresh (superOf dim S α (fun x => π (F x))))
    (hold : ∀ q ∈ old, q < dim ∧
      (∀ x ∈ S, ∀ f, P x f → P x (update f q (!(f q)))) ∧
      (∀ f, π (update f q (!(f q))) = update (π f) q (!(π f q))))
    (F : ι → Nat → Bool) (hF : ∀ x ∈ S, P x (F x)) :
    c_eval C (mix dim old (superOf dim S α F)) =
      z • mix dim (old ++ fresh) (superOf dim S α (fun x => π (F x))) := by
  induction old generalizing F with
  | nil => simpa only [mix_nil, List.nil_append] using hstep F hF
  | cons q old ih =>
      have hq := hold q List.mem_cons_self
      have ht := fun r hr => hold r (List.mem_cons_of_mem _ hr)
      rw [mix_cons, ← mix_xConj, xConj_superOf dim q hq.1, c_eval_add,
        ih ht F hF, ih ht (fun x => update (F x) q (!(F x q)))
          (fun x hx => hq.2.1 x hx (F x) (hF x hx))]
      have he : superOf dim S α (fun x => π (update (F x) q (!(F x q)))) =
          superOf dim S α (fun x => update (π (F x)) q (!(π (F x) q))) := by
        classical
        unfold superOf
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        dsimp only
        rw [hq.2.2 (F x), hq.2.2 (F y)]
      rw [he, ← xConj_superOf dim q hq.1]
      simp only [List.cons_append, mix_cons, mix_xConj, smul_add]

/-- The proved command is the lowering of the source's record-distinct release idiom. -/
theorem phaseRelease_lower (dim off : Nat) (aenv : ArrEnv) (env : VarEnv)
    (q r : GExpr) (phase : Circ) (P : BaseCom dim)
    (hP : phase.toBaseCom aenv dim env off = some P) :
    (Circ.seq (.H q) (.seq (.measure q r) (.cif r (.seq phase (.X q))))).toBaseCom
      aenv dim env off =
      some (Com.useq (Com.embedU (BaseUCom.H (off + q.eval env aenv)))
        (Com.useq (writeCell dim (off + q.eval env aenv) (r.eval env aenv))
          (Com.meas (r.eval env aenv)
            (Com.useq P (Com.embedU (BaseUCom.X (off + q.eval env aenv)))) Com.cskip))) := by
  simp [Circ.toBaseCom, hP, writeCell]

/-- The phase-corrected X-basis release retains both measurement records. Its second
branch carries the relative phase, which a basis-state-only contract cannot detect. -/
theorem phaseRelease_pair (dim q r : Nat) (hq : q < dim) (hr : r < dim) (hqr : q ≠ r)
    (P : BaseCom dim) (ω : (Nat → Bool) → ℂ)
    (hP : ∀ a b, c_eval P (outerOf dim a b) =
      (ω a * star (ω b)) • outerOf dim a b)
    (f g : Nat → Bool) (hf : f r = false) (hg : g r = false) :
    c_eval (Com.useq (Com.embedU (BaseUCom.H q))
      (Com.useq (writeCell dim q r)
        (Com.meas r (Com.useq P (Com.embedU (BaseUCom.X q))) Com.cskip)))
      (outerOf dim f g) =
      (1 / 2 : ℂ) • outerOf dim (update (update f q false) r false)
        (update (update g q false) r false)
      + ((if f q then (-1 : ℂ) else 1) * (if g q then (-1 : ℂ) else 1)
          * (ω (update (update f q true) r true)
            * star (ω (update (update g q true) r true))) * (1 / 2))
        • outerOf dim (update (update f q false) r true)
          (update (update g q false) r true) := by
  have hb : ∀ a b,
      c_eval (Com.useq P (Com.embedU (BaseUCom.X q))) (outerOf dim a b) =
        (ω a * star (ω b)) • outerOf dim (update a q (!a q)) (update b q (!b q)) := by
    intro a b
    show c_eval (Com.embedU (BaseUCom.X q)) (c_eval P _) = _
    rw [hP, c_eval_smul, embedU_X_pair dim q hq, one_smul]
  have hx (a : Nat → Bool) :
      update (update (update a q true) r true) q false =
        update (update a q false) r true := by
    rw [update_comm (update a q true) r q true false (Ne.symm hqr), update_idem]
  show c_eval (Com.meas r _ Com.cskip)
    (c_eval (writeCell dim q r) (c_eval (Com.embedU (BaseUCom.H q)) _)) = _
  rw [embedU_H_outer dim q hq f g]
  simp only [c_eval_add, c_eval_smul]
  rw [writeCell_pair_clean dim q r hq hr _ _
      (by simp [update, Ne.symm hqr, hf])
      (by simp [update, Ne.symm hqr, hg]),
    writeCell_pair_clean dim q r hq hr _ _
      (by simp [update, Ne.symm hqr, hf])
      (by simp [update, Ne.symm hqr, hg]),
    writeCell_pair_clean dim q r hq hr _ _
      (by simp [update, Ne.symm hqr, hf])
      (by simp [update, Ne.symm hqr, hg]),
    writeCell_pair_clean dim q r hq hr _ _
      (by simp [update, Ne.symm hqr, hf])
      (by simp [update, Ne.symm hqr, hg])]
  simp only [update_eq, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
    zero_smul, one_smul, c_eval_zero, smul_zero, add_zero, zero_add]
  rw [cif_pair_channel dim r hr _ _ _ hb, cif_pair_channel dim r hr _ _ _ hb]
  have hval (a : Nat → Bool) : update (update a q true) r true q = true := by
    simp [update, hqr]
  simp only [cifKappa, cifSem, update_eq, Bool.false_eq_true, if_true, if_false,
    one_smul, hval, Bool.not_true, hx, smul_smul]
  congr 1
  congr 1
  ring

/-- The phase condition removes the measured lookup value without destroying its
coherence with the address. The fresh record becomes an independent fair bit. -/
theorem phaseRelease_pair_cancel (dim q r : Nat) (hq : q < dim) (hr : r < dim)
    (hqr : q ≠ r) (P : BaseCom dim) (ω : (Nat → Bool) → ℂ)
    (hP : ∀ a b, c_eval P (outerOf dim a b) =
      (ω a * star (ω b)) • outerOf dim a b)
    (f g : Nat → Bool) (hf : f r = false) (hg : g r = false)
    (hphase : (if f q then (-1 : ℂ) else 1) * (if g q then (-1 : ℂ) else 1)
      * (ω (update (update f q true) r true)
        * star (ω (update (update g q true) r true))) = 1) :
    c_eval (Com.useq (Com.embedU (BaseUCom.H q))
      (Com.useq (writeCell dim q r)
        (Com.meas r (Com.useq P (Com.embedU (BaseUCom.X q))) Com.cskip)))
      (outerOf dim f g) =
      (1 / 2 : ℂ) • outerOf dim (update (update f q false) r false)
        (update (update g q false) r false)
      + (1 / 2 : ℂ) • outerOf dim (update (update f q false) r true)
        (update (update g q false) r true) := by
  rw [phaseRelease_pair dim q r hq hr hqr P ω hP f g hf hg, hphase, one_mul]

#verify_clean mix_preserves_cells
#verify_clean phaseRelease_lower
#verify_clean phaseRelease_pair
#verify_clean phaseRelease_pair_cancel
#verify_clean xConj_outerOf
#verify_clean fresh_record_pair_mix
#verify_clean xConj_superOf
#verify_clean family_channel_mix

end FormalRV.QParamSpec.Hoare
