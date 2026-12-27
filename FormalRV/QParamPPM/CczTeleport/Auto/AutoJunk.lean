import FormalRV.QParamPPM.CczTeleport.Auto.AutoCapsule
import FormalRV.QParamPPM.CczTeleport.Junk

/-!
# The `|AutoCCZ>` template's junk leaves every other wire's support alone

`autoJunk` acts on the nine sites, the nine reset records and the eighteen template records; a
wire outside them that is clean stays clean (`autoJunk_supp`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView

variable {dim : Nat}

theorem within_autoAnc {S : List Nat} {x y z p1 q1 p2 q2 p3 q3 : Fin dim}
    (h : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → (q : Nat) ∈ S)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) :
    Within S (autoAnc x y z p1 q1 p2 q2 p3 q3 ma mb mc sx sy sz s1 s2 t1 t2 w1 w2) := by
  have cw : ∀ q : Fin dim, q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → ∀ U,
      Within S (rv dim (wireOp dim q U)) := by
    intro q hq U; rw [rv_wireOp]; exact Within.pad (h q hq) U
  have cj : ∀ p q : Fin dim, p ∈ [x, y, z, p1, q1, p2, q2, p3, q3] →
      q ∈ [x, y, z, p1, q1, p2, q2, p3, q3] → ∀ c s1 s2 : Bool,
      Within S (rv dim (junkP p q c s1 s2)) := by
    intro p q hp hq c s1 s2
    unfold junkP
    cases c
    · rw [ite_eq_right Bool.false_ne_true, rv_mul]; exact (cw q hq _).mul (cw p hp _)
    · rw [ite_eq_left rfl, rv_mul]; exact (cw q hq _).mul (cw p hp _)
  unfold autoAnc
  rw [rv_mul, rv_mul, rv_mul, rv_mul, rv_mul]
  exact ((cw x (by simp) _).mul ((cw y (by simp) _).mul (cw z (by simp) _))).mul
    ((cj p3 q3 (by simp) (by simp) _ _ _).mul ((cj p2 q2 (by simp) (by simp) _ _ _).mul
      (cj p1 q1 (by simp) (by simp) _ _ _)))

theorem fresh_clean {w a b c : Nat} (h1 : w ≠ a) (h2 : w ≠ b) (h3 : w ≠ c) :
    ComFresh w (cleanCom a b c : BaseCom dim) := by
  simp only [cleanCom, ComFresh, BaseUCom.X, BaseUCom.is_fresh, and_true]
  first | exact ⟨⟨h1, h1⟩, ⟨h2, h2⟩, ⟨h3, h3⟩⟩ | omega

set_option maxHeartbeats 1000000 in
/-- **The template's junk keeps a clean outside wire clean.** -/
theorem autoJunk_supp (x y z p1 q1 p2 q2 p3 q3 : Fin dim) (rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : Nat)
    (m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ : Nat)
    {w : Nat} (hwlt : w < dim)
    (hw : w ∉ [(x : Nat), (y : Nat), (z : Nat), (p1 : Nat), (q1 : Nat), (p2 : Nat), (q2 : Nat), (p3 : Nat),
      (q3 : Nat), rx, ry, rz, r₃, r₄, r₅, r₆, r₇, r₈,
      m₁, m₂, m₃, s₁, s₂, s₃, za₁, za₂, xa₁, xa₂, zb₁, zb₂, xb₁, xb₂, zc₁, zc₂, xc₁, xc₂])
    {σ : DensityMat dim} (hσ : SuppAt dim w false σ) :
    SuppAt dim w false (autoJunk x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈
      m₁ m₂ m₃ s₁ s₂ s₃ za₁ za₂ xa₁ xa₂ zb₁ zb₂ xb₁ xb₂ zc₁ zc₂ xc₁ xc₂ σ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
  obtain ⟨wx, wy, wz, wp1, wq1, wp2, wq2, wp3, wq3, wrx, wry, wrz, wr₃, wr₄, wr₅, wr₆, wr₇, wr₈,
    wm₁, wm₂, wm₃, ws₁, ws₂, ws₃, wza₁, wza₂, wxa₁, wxa₂, wzb₁, wzb₂, wxb₁, wxb₂, wzc₁, wzc₂,
    wxc₁, wxc₂⟩ := hw
  have hf1 : ComFresh w (autoResetCom x y z p1 q1 p2 q2 p3 q3 rx ry rz r₃ r₄ r₅ r₆ r₇ r₈) :=
    ⟨⟨mzInto_fresh wx wrx, mzInto_fresh wy wry, mzInto_fresh wz wrz⟩,
      ⟨mzInto_fresh wp1 wr₃, mzInto_fresh wq1 wr₄, mzInto_fresh wp2 wr₅⟩,
      ⟨mzInto_fresh wq2 wr₆, mzInto_fresh wp3 wr₇, mzInto_fresh wq3 wr₈⟩⟩
  have hf2 : ComFresh w (autoCleanCom rx ry rz r₃ r₄ r₅ r₆ r₇ r₈ : BaseCom dim) :=
    ⟨fresh_clean wrx wry wrz, fresh_clean wr₃ wr₄ wr₅, fresh_clean wr₆ wr₇ wr₈⟩
  have hbase := suppAt_c_eval_of_fresh hwlt _ hf1 (suppAt_c_eval_of_fresh hwlt _ hf2 hσ)
  unfold autoJunk
  refine suppAt_sum' _ _ fun i _ ↦ suppAt_smul' _ (suppAt_conjBy _
    ((within_autoAnc (S := [(x : Nat), y, z, p1, q1, p2, q2, p3, q3]) (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h | h | h | h | h | h <;> simp [h]) _ _ _ _ _ _ _ _ _ _ _ _ w
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨wx, wy, wz, wp1, wq1, wp2, wq2, wp3, wq3⟩)).proj false) ?_)
  unfold allRecs
  exact pairT_supp_other (Ne.symm wzc₁) (Ne.symm wzc₂) (Ne.symm wxc₁) (Ne.symm wxc₂) _ _ _ _
    (pairT_supp_other (Ne.symm wzb₁) (Ne.symm wzb₂) (Ne.symm wxb₁) (Ne.symm wxb₂) _ _ _ _
      (pairT_supp_other (Ne.symm wza₁) (Ne.symm wza₂) (Ne.symm wxa₁) (Ne.symm wxa₂) _ _ _ _
        (recs_other (by simp [wm₁, wm₂, wm₃, ws₁, ws₂, ws₃]) _ false hbase)))

end FormalRV.QParamPPM.CczTeleport
