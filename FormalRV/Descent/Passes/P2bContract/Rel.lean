import FormalRV.Descent.Passes.P2bContract.Leaves
import FormalRV.Descent.Passes.P2bContract.HLeaf

/-!
# The frame relation between a source body and its controlled rewrite

`Rel c W B P`: the source body executes to `B`, its controlled rewrite to `P`; both are
measurement-free, and whenever `B` is well typed and touches neither the control `c` nor any
wire of `W` (`Fct`), the matrix of `P` agrees with `|0⟩⟨0|_c + |1⟩⟨1|_c · B` on every state clean
on `W`.  It is closed under sequencing and folds (loops), and the window rule (copy the control,
run the inner frame, uncopy) maps an inner relation at `(c', W \ {c'})` to an outer one at
`(c, W)` (`window_agree`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
open FormalRV.QParamSpec.CorpusShorRow.ControlLift (leafWT_useq_iff leafWT_embedU_iff)
open Matrix

variable {dim : Nat}

/-- What the frame needs of the source body's execution: well typed, and touching neither the
control nor a clean wire. -/
def Fct (c : Nat) (W : List Nat) (B : BaseCom dim) : Prop :=
  Com.LeafWT B ∧ c ∉ B.leafWires ∧ ∀ w ∈ W, w ∉ B.leafWires

/-- The frame relation. -/
def Rel (c : Nat) (W : List Nat) (B P : BaseCom dim) : Prop :=
  MeasFree B ∧ MeasFree P ∧ (Fct c W B → AgreeOn W (comMat P) (frameM dim c (comMat B)))

theorem fct_useq {c : Nat} {W : List Nat} {X Y : BaseCom dim} (h : Fct c W (Com.useq X Y)) :
    Fct c W X ∧ Fct c W Y := by
  obtain ⟨hwt, hc, hW⟩ := h
  obtain ⟨hx, hy⟩ := (leafWT_useq_iff X Y).mp hwt
  simp only [Com.leafWires_useq, List.mem_append, not_or] at hc hW
  exact ⟨⟨hx, hc.1, fun w hw ↦ (hW w hw).1⟩, ⟨hy, hc.2, fun w hw ↦ (hW w hw).2⟩⟩

theorem rel_skip {c : Nat} (hc : c < dim) (W : List Nat) : Rel c W (Com.cskip : BaseCom dim) Com.cskip :=
  ⟨trivial, trivial, fun _ ↦ by rw [comMat_cskip, frameM_one hc]; rfl⟩

theorem rel_useq {c : Nat} {W : List Nat} (hcW : c ∉ W) {X Y X' Y' : BaseCom dim}
    (hx : Rel c W X X') (hy : Rel c W Y Y') : Rel c W (Com.useq X Y) (Com.useq X' Y') := by
  obtain ⟨mx, mx', ax⟩ := hx
  obtain ⟨my, my', ay⟩ := hy
  refine ⟨⟨mx, my⟩, ⟨mx', my'⟩, fun hf ↦ ?_⟩
  obtain ⟨fx, fy⟩ := fct_useq hf
  rw [comMat_useq, comMat_useq, frameM_mul X Y my fy.2.1]
  exact agreeOn_mul (ax fx) (ay fy)
    (frameM_comm_cleanP hcW (cleanP_comm_comMat X mx W fx.2.2))

theorem rel_foldl {c : Nat} {W : List Nat} (hcW : c ∉ W) (X Y : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (S S' : BaseCom dim), Rel c W S S' → (∀ k ∈ ks, Rel c W (X k) (Y k)) →
      Rel c W (ks.foldl (fun acc k ↦ Com.useq acc (X k)) S)
        (ks.foldl (fun acc k ↦ Com.useq acc (Y k)) S')
  | [], _, _, h, _ => h
  | k :: ks, S, S', h, hk =>
      rel_foldl hcW X Y ks _ _ (rel_useq hcW h (hk k (by simp))) (fun j hj ↦ hk j (by simp [hj]))

theorem rel_foldr {c : Nat} {W : List Nat} (hc : c < dim) (hcW : c ∉ W) (X Y : Nat → BaseCom dim) :
    ∀ (ks : List Nat), (∀ k ∈ ks, Rel c W (X k) (Y k)) →
      Rel c W (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
        (ks.foldr (fun k acc ↦ Com.useq (Y k) acc) Com.cskip)
  | [], _ => rel_skip hc W
  | k :: ks, hk => rel_useq hcW (hk k (by simp)) (rel_foldr hc hcW X Y ks (fun j hj ↦ hk j (by simp [hj])))

/-! ## The window -/

theorem agreeOn_apply {W : List Nat} (hW : ∀ w ∈ W, w < dim) {M N : Square dim}
    (h : AgreeOn W M N) {f : Nat → Bool} (hf : CleanF W f) :
    M * f_to_vec dim f = N * f_to_vec dim f := by
  have := congrArg (· * f_to_vec dim f) h
  simp only [Matrix.mul_assoc, cleanP_clean hW hf] at this
  exact this

theorem frame_apply_off {q : Nat} (hq : q < dim) {f : Nat → Bool} (hfq : f q = false) {M : Square dim}
    (hM : pad_u dim q proj1 * M = M * pad_u dim q proj1) :
    frameM dim q M * f_to_vec dim f = f_to_vec dim f := by
  unfold frameM
  rw [Matrix.add_mul, hM, Matrix.mul_assoc, pad_u_proj0_on_f_to_vec dim q hq f,
    pad_u_proj1_on_f_to_vec dim q hq f, hfq]
  simp

theorem frame_apply_on {q : Nat} (hq : q < dim) {f : Nat → Bool} (hfq : f q = true) {M : Square dim}
    (hM : pad_u dim q proj1 * M = M * pad_u dim q proj1) :
    frameM dim q M * f_to_vec dim f = M * f_to_vec dim f := by
  unfold frameM
  rw [Matrix.add_mul, hM, Matrix.mul_assoc, pad_u_proj0_on_f_to_vec dim q hq f,
    pad_u_proj1_on_f_to_vec dim q hq f, hfq]
  simp

/-- ★★ **The window rule.**  Copy the control `c` onto the clean wire `c'`, run a block that
agrees with the frame of `c'` over `M` on the states clean on `W \ {c'}`, and undo the copy: the
result agrees with the frame of `c` over `M` on the states clean on `W`.  `M` must not touch
`c` or `c'` (it commutes with the one-wire operators there). -/
theorem window_agree {W : List Nat} (hW : ∀ w ∈ W, w < dim) {c c' : Nat} (hc : c < dim)
    (hc'W : c' ∈ W) (hcW : c ∉ W) {T M : Square dim}
    (hMc0 : pad_u dim c proj0 * M = M * pad_u dim c proj0)
    (hMc1 : pad_u dim c proj1 * M = M * pad_u dim c proj1)
    (hMc'1 : pad_u dim c' proj1 * M = M * pad_u dim c' proj1)
    (hMc'x : pad_u dim c' σx * M = M * pad_u dim c' σx)
    (hT : AgreeOn (W.filter (fun w ↦ w ≠ c')) T (frameM dim c' M)) :
    AgreeOn W (uc_eval (BaseUCom.CNOT c c' : BaseUCom dim) * (T * uc_eval (BaseUCom.CNOT c c' : BaseUCom dim)))
      (frameM dim c M) := by
  have hc' : c' < dim := hW c' hc'W
  have hcc' : c ≠ c' := fun h ↦ hcW (h ▸ hc'W)
  have hW' : ∀ w ∈ W.filter (fun w ↦ w ≠ c'), w < dim :=
    fun w hw ↦ hW w (List.mem_filter.mp hw).1
  apply agreeOn_of_basis hW
  intro f hf
  have hfc' : f c' = false := hf c' hc'W
  rw [Matrix.mul_assoc, Matrix.mul_assoc, f_to_vec_CNOT_proved dim c c' f hc hc' hcc', hfc',
    Bool.false_xor]
  set g := update f c' (f c) with hg
  have hgclean : CleanF (W.filter (fun w ↦ w ≠ c')) g := by
    intro w hw
    obtain ⟨hwW, hwc⟩ := List.mem_filter.mp hw
    have hwc' : w ≠ c' := by simpa using hwc
    rw [hg, update_neq _ _ _ _ hwc']
    exact hf w hwW
  rw [agreeOn_apply hW' hT hgclean]
  have hcnotM : uc_eval (BaseUCom.CNOT c c' : BaseUCom dim) * M = M * uc_eval (BaseUCom.CNOT c c' : BaseUCom dim) := by
    rw [uc_eval_CNOT, Matrix.add_mul, Matrix.mul_add, hMc0, Matrix.mul_assoc, hMc'x,
      ← Matrix.mul_assoc, hMc1, Matrix.mul_assoc]
  cases hfc : f c
  · have hgf : g = f := by
      rw [hg, hfc, ← hfc']; exact update_self f c'
    rw [hgf, frame_apply_off hc' hfc' hMc'1, frame_apply_off hc hfc hMc1,
      f_to_vec_CNOT_proved dim c c' f hc hc' hcc', hfc', hfc, Bool.false_xor, ← hfc', update_self]
  · have hgc' : g c' = true := by rw [hg, update_eq, hfc]
    have hgc : g c = true := by rw [hg, update_neq _ _ _ _ hcc', hfc]
    rw [frame_apply_on hc' hgc' hMc'1, frame_apply_on hc hfc hMc1, ← Matrix.mul_assoc, hcnotM,
      Matrix.mul_assoc, f_to_vec_CNOT_proved dim c c' g hc hc' hcc', hgc', hgc]
    have hgf : update g c' (xor true true) = f := by
      rw [hg, update_idem]; simp only [Bool.xor_self]; rw [← hfc']; exact update_self f c'
    rw [hgf]

/-- ★★ **The window rule, as a relation.**  The inner frame `(c', W \ {c'})` around the twin's
execution `Pw` becomes the outer frame `(c, W)` around copy ⨾ `Pw` ⨾ uncopy. -/
theorem rel_window {W : List Nat} (hW : ∀ w ∈ W, w < dim) {c c' : Nat} (hc : c < dim)
    (hc'W : c' ∈ W) (hcW : c ∉ W) {B Pw : BaseCom dim}
    (h : Rel c' (W.filter (fun w ↦ w ≠ c')) B Pw) :
    Rel c W B (Com.useq (Com.useq (Com.embedU (BaseUCom.CNOT c c')) Pw) (Com.embedU (BaseUCom.CNOT c c'))) := by
  obtain ⟨mB, mP, hag⟩ := h
  refine ⟨mB, ⟨⟨trivial, mP⟩, trivial⟩, fun hf ↦ ?_⟩
  obtain ⟨hwt, hcB, hWB⟩ := hf
  have hc'B : c' ∉ B.leafWires := hWB c' hc'W
  have hf' : Fct c' (W.filter (fun w ↦ w ≠ c')) B :=
    ⟨hwt, hc'B, fun w hw ↦ hWB w (List.mem_filter.mp hw).1⟩
  simp only [comMat_useq, comMat_embedU]
  rw [← Matrix.mul_assoc]
  have := window_agree hW hc hc'W hcW (pad_u_comm_comMat proj0 B mB hcB)
    (pad_u_comm_comMat proj1 B mB hcB) (pad_u_comm_comMat proj1 B mB hc'B)
    (pad_u_comm_comMat σx B mB hc'B) (hag hf')
  rw [Matrix.mul_assoc]
  exact this

end FormalRV.Descent.Passes.P2bContract
