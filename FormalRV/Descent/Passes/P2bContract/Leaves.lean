import FormalRV.Descent.Passes.P2bContract.Clean

/-!
# The leaf rules of `ctrlOneG`, as matrices

Each rewrite of one leaf, read as the matrix of its lowering, against the frame matrix of the
control over the leaf's own matrix:

* `X t` ↦ `CX c t`: equal (`cnot_frame`);
* `CX a t` ↦ `CCX c a t`: equal (`ccx_frame`);
* `Rz t λ` ↦ `ctrl c (Rz t λ)` (the lowering's five-gate controlled phase): equal (`crz_frame`);
* `CCX a b t` ↦ `CCX c a s ⨾ CCX s b t ⨾ CCX c a s`: equal on every state with `s = |0⟩`
  (`toffoli3_agree`), and not equal in general: the scratch wire is load-bearing.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
open Matrix

variable {dim : Nat}

theorem uc_eval_X (t : Nat) : uc_eval (BaseUCom.X t : BaseUCom dim) = pad_u dim t σx := by
  show pad_u dim t (rotation Real.pi 0 Real.pi) = _
  rw [rotation_X]

theorem uc_eval_CNOT (c t : Nat) :
    uc_eval (BaseUCom.CNOT c t : BaseUCom dim) = pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx :=
  rfl

theorem uc_eval_Rz (lam : ℝ) (t : Nat) :
    uc_eval (BaseUCom.Rz lam t : BaseUCom dim) = pad_u dim t (rotation 0 0 lam) := rfl

/-- `X t` under control `c` is `CX c t`, exactly. -/
theorem cnot_frame (c t : Nat) :
    uc_eval (BaseUCom.CNOT c t : BaseUCom dim) = frameM dim c (uc_eval (BaseUCom.X t : BaseUCom dim)) := by
  rw [uc_eval_CNOT, uc_eval_X]; rfl

/-- `CX a t` under control `c` is `CCX c a t`, exactly. -/
theorem ccx_frame {c a t : Nat} (hc : c < dim) (ha : a < dim) (ht : t < dim) (hca : c ≠ a)
    (hct : c ≠ t) (hat : a ≠ t) :
    uc_eval (BaseUCom.CCX c a t : BaseUCom dim) = frameM dim c (uc_eval (BaseUCom.CNOT a t : BaseUCom dim)) :=
  FormalRV.SQIRPort.uc_eval_CCX_eq_controlled_CNOT c a t hc ha ht hca hct hat

/-- The five-gate controlled phase the lowering emits for `ctrl c (Rz t k)`, as the lowering
spells it. -/
noncomputable def crzU (c t : Nat) (lam : ℝ) : BaseUCom dim :=
  UCom.seq (BaseUCom.Rz (lam / 2) c)
    (UCom.seq (BaseUCom.CNOT c t)
      (UCom.seq (BaseUCom.Rz (-(lam / 2)) t)
        (UCom.seq (BaseUCom.CNOT c t)
          (BaseUCom.Rz (lam / 2) t))))

/-- `Rz t λ` under control `c` is the lowering's controlled phase, exactly. -/
theorem crz_frame {c t : Nat} (hc : c < dim) (ht : t < dim) (hct : c ≠ t) (lam : ℝ) :
    uc_eval (crzU c t lam : BaseUCom dim) = frameM dim c (uc_eval (BaseUCom.Rz lam t : BaseUCom dim)) := by
  have h := FormalRV.SQIRPort.uc_eval_controlled_Rz_eq_pad_ctrl (dim := dim) c t hc ht hct lam
  exact h

/-- ★ **The three Toffolis through a clean scratch wire are the controlled Toffoli.**  On every
basis state with `s = 0`: the first writes `c ∧ a` to `s`, the second flips `t` by `s ∧ b`, the
third restores `s`. -/
theorem toffoli3_agree {W : List Nat} (hW : ∀ w ∈ W, w < dim) {c a b t s : Nat} (hsW : s ∈ W)
    (hc : c < dim) (ha : a < dim) (hb : b < dim) (ht : t < dim)
    (hca : c ≠ a) (hcb : c ≠ b) (hct : c ≠ t) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (hsc : s ≠ c) (hsa : s ≠ a) (hsb : s ≠ b) (hst : s ≠ t) :
    AgreeOn W
      (uc_eval (BaseUCom.CCX c a s : BaseUCom dim) *
        (uc_eval (BaseUCom.CCX s b t : BaseUCom dim) * uc_eval (BaseUCom.CCX c a s : BaseUCom dim)))
      (frameM dim c (uc_eval (BaseUCom.CCX a b t : BaseUCom dim))) := by
  have hs : s < dim := hW s hsW
  apply agreeOn_of_basis hW
  intro f hf
  have hfs : f s = false := hf s hsW
  rw [Matrix.mul_assoc, Matrix.mul_assoc,
    f_to_vec_CCX_proved dim c a s hc ha hs hca (Ne.symm hsc) (Ne.symm hsa) f,
    f_to_vec_CCX_proved dim s b t hs hb ht hsb hst hbt,
    f_to_vec_CCX_proved dim c a s hc ha hs hca (Ne.symm hsc) (Ne.symm hsa)]
  unfold frameM
  rw [Matrix.add_mul, Matrix.mul_assoc, f_to_vec_CCX_proved dim a b t ha hb ht hab hat hbt f,
    pad_u_proj0_on_f_to_vec dim c hc f, pad_u_proj1_on_f_to_vec dim c hc]
  have hct' : update f t (xor (f t) (f a && f b)) c = f c := update_neq _ _ _ _ hct
  rw [hct']
  cases hfc : f c
  · simp only [if_false, add_zero, Bool.false_eq_true]
    congr 1
    funext k
    simp only [update]
    split_ifs <;> simp_all
  · simp only [if_true, zero_add]
    congr 1
    funext k
    simp only [update]
    split_ifs <;> simp_all

end FormalRV.Descent.Passes.P2bContract
