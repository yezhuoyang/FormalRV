import FormalRV.QParamPPM.CczTeleport.Invis

/-!
# The `|CCZ>` template's junk leaves every other wire's support alone

`cczJunk` acts on the three ancillas, the nine records and the gadgets' wires; a wire outside
them that is clean stays clean (`cczJunk_supp`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel

variable {dim : Nat}

theorem suppAt_smul' {k : Nat} {b : Bool} (c : ℂ) {σ : DensityMat dim} (h : SuppAt dim k b σ) :
    SuppAt dim k b (c • σ) := by
  show _ * (c • σ) * _ = _
  rw [Matrix.mul_smul, Matrix.smul_mul, h]

theorem suppAt_sum' {k : Nat} {b : Bool} {ι : Type*} (s : Finset ι) (f : ι → DensityMat dim)
    (h : ∀ i ∈ s, SuppAt dim k b (f i)) : SuppAt dim k b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    show _ * (∑ i ∈ (∅ : Finset ι), f i) * _ = _
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact suppAt_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- ★ **The template's junk keeps a clean outside wire clean.** -/
theorem cczJunk_supp (x y z : Fin dim) (rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ : Nat)
    (J₁ J₂ J₃ : DensityMat dim → DensityMat dim) (W₁ W₂ W₃ : List Nat)
    (h₁ : LocalJ W₁ J₁) (h₂ : LocalJ W₂ J₂) (h₃ : LocalJ W₃ J₃) {w : Nat} (hwlt : w < dim)
    (hw : w ∉ [(x : Nat), y, z, rx, ry, rz, m₁, m₂, m₃, s₁, s₂, s₃])
    (hw₁ : w ∉ W₁) (hw₂ : w ∉ W₂) (hw₃ : w ∉ W₃) {σ : DensityMat dim}
    (hσ : SuppAt dim w false σ) :
    SuppAt dim w false (cczJunk x y z rx ry rz m₁ m₂ m₃ s₁ s₂ s₃ J₁ J₂ J₃ σ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨wx, wy, wz, wrx, wry, wrz, wm₁, wm₂, wm₃, ws₁, ws₂, ws₃⟩ := hw
  have hf1 : ComFresh w (resetCom x y z rx ry rz : BaseCom dim) :=
    ⟨mzInto_fresh wx wrx, mzInto_fresh wy wry, mzInto_fresh wz wrz⟩
  have hf2 : ComFresh w (cleanCom rx ry rz : BaseCom dim) := by
    simp only [cleanCom, ComFresh, BaseUCom.X, BaseUCom.is_fresh, and_true]
    omega
  have hbase : SuppAt dim w false (c_eval (resetCom x y z rx ry rz)
      (c_eval (cleanCom rx ry rz) σ)) :=
    suppAt_c_eval_of_fresh hwlt (resetCom x y z rx ry rz) hf1
      (suppAt_c_eval_of_fresh hwlt (cleanCom rx ry rz) hf2 hσ)
  have hanc : ∀ p, Within [(x : Nat), y, z] (ancP x y z p) := fun p ↦
    Within.mul (Within.pad (by simp) _) (Within.mul (Within.pad (by simp) _)
      (Within.pad (by simp) _))
  unfold cczJunk
  refine suppAt_sum' _ _ fun p _ ↦ ?_
  have hin : SuppAt dim w false ((cw p * star (cw p)) • conjBy (ancP x y z p)
      (recs m₁ m₂ m₃ s₁ s₂ s₃ p (c_eval (resetCom x y z rx ry rz)
        (c_eval (cleanCom rx ry rz) σ)))) :=
    suppAt_smul' _ (suppAt_conjBy _ ((hanc p w (by simp [wx, wy, wz])).proj false)
      (recs_other (by simp [wm₁, wm₂, wm₃, ws₁, ws₂, ws₃]) p false hbase))
  have g1 : ∀ τ, SuppAt dim w false τ → SuppAt dim w false (G₁ J₁ p τ) := by
    intro τ hτ
    unfold G₁
    split_ifs
    · exact h₁.supp hw₁ false hτ
    · exact hτ
  have g2 : ∀ τ, SuppAt dim w false τ → SuppAt dim w false (G₂ J₁ J₂ p τ) := by
    intro τ hτ
    unfold G₂
    split_ifs
    · exact h₂.supp hw₂ false (g1 τ hτ)
    · exact g1 τ hτ
  unfold G₃
  split_ifs
  · exact h₃.supp hw₃ false (g2 _ hin)
  · exact g2 _ hin

end FormalRV.QParamPPM.CczTeleport
