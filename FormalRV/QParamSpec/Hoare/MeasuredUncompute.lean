import FormalRV.QParamSpec.Hoare.ExpMeasure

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
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.Shor.Program.GateLang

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

#verify_clean phaseRelease_lower
#verify_clean phaseRelease_pair
#verify_clean phaseRelease_pair_cancel

end FormalRV.QParamSpec.Hoare
