import FormalRV.Audit.Textbook.Semantic.Composition.ControlMatrixLift
import FormalRV.QPE.ControlCompileAdequacy

/-!
# Clean wires, and agreement of two unitaries on the states clean on them

`cleanP W` projects onto the basis states that are `|0⟩` on every wire of `W`.  Two matrices
*agree on `W`* when they agree after that projection: `M · Π_W = N · Π_W`.  For a channel given
by conjugation this is equality of the channels on every density matrix supported on the clean
subspace (`conj_agree`).

The frame matrix of a control `c` over a body matrix `M` is `|0⟩⟨0|_c + |1⟩⟨1|_c · M`, the matrix
`Com.control?` compiles to (`ControlMatrixLift.comMat_control?`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.P2bContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShorRow.ControlMatrixLift
open Matrix

variable {dim : Nat}

/-- `Π_W`: the projector onto the states that are `|0⟩` on every wire of `W`. -/
noncomputable def cleanP (dim : Nat) : List Nat → Square dim
  | [] => 1
  | w :: W => pad_u dim w proj0 * cleanP dim W

/-- A basis label clean on `W`. -/
def CleanF (W : List Nat) (f : Nat → Bool) : Prop := ∀ w ∈ W, f w = false

theorem cleanP_clean {W : List Nat} (hW : ∀ w ∈ W, w < dim) {f : Nat → Bool}
    (hf : CleanF W f) : cleanP dim W * f_to_vec dim f = f_to_vec dim f := by
  induction W with
  | nil => simp [cleanP]
  | cons w W ih =>
      have hw : w < dim := hW w (by simp)
      have hfw : f w = false := hf w (by simp)
      rw [cleanP, Matrix.mul_assoc, ih (fun v hv ↦ hW v (by simp [hv]))
        (fun v hv ↦ hf v (by simp [hv])), pad_u_proj0_on_f_to_vec dim w hw f, hfw]
      simp

theorem cleanP_dirty {W : List Nat} (hW : ∀ w ∈ W, w < dim) {f : Nat → Bool}
    (hf : ¬ CleanF W f) : cleanP dim W * f_to_vec dim f = 0 := by
  induction W with
  | nil => exact absurd (fun w hw ↦ absurd hw (by simp)) hf
  | cons w W ih =>
      have hw : w < dim := hW w (by simp)
      have hW' : ∀ v ∈ W, v < dim := fun v hv ↦ hW v (by simp [hv])
      rw [cleanP, Matrix.mul_assoc]
      by_cases hc : CleanF W f
      · rw [cleanP_clean hW' hc, pad_u_proj0_on_f_to_vec dim w hw f]
        have hfw : f w = true := by
          by_contra hne
          apply hf
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · simpa using hne
          · exact hc v hv
        simp [hfw]
      · rw [ih hW' hc, Matrix.mul_zero]

theorem proj0_conjTranspose : proj0ᴴ = proj0 := by
  unfold proj0
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem pad0_comm (w v : Nat) :
    pad_u dim w proj0 * pad_u dim v proj0 = pad_u dim v proj0 * pad_u dim w proj0 := by
  by_cases h : w = v
  · subst h; rfl
  · exact pad_u_disjoint_comm' dim w v proj0 proj0 h

theorem cleanP_comm_pad0 (w : Nat) :
    ∀ W : List Nat, pad_u dim w proj0 * cleanP dim W = cleanP dim W * pad_u dim w proj0
  | [] => by simp [cleanP]
  | v :: W => by
      rw [cleanP, ← Matrix.mul_assoc, pad0_comm w v, Matrix.mul_assoc, cleanP_comm_pad0 w W,
        Matrix.mul_assoc]

theorem cleanP_idem : ∀ W : List Nat, cleanP dim W * cleanP dim W = cleanP dim W
  | [] => by simp [cleanP]
  | w :: W => by
      rw [cleanP, Matrix.mul_assoc, ← Matrix.mul_assoc (cleanP dim W), ← cleanP_comm_pad0 w W,
        Matrix.mul_assoc, cleanP_idem W, ← Matrix.mul_assoc, padq_p0_p0]

theorem cleanP_herm : ∀ W : List Nat, (cleanP dim W)ᴴ = cleanP dim W
  | [] => by simp [cleanP]
  | w :: W => by
      rw [cleanP, Matrix.conjTranspose_mul, cleanP_herm W, pad_u_conjTranspose, proj0_conjTranspose,
        cleanP_comm_pad0]

theorem cleanP_comm_pad {c : Nat} (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ W : List Nat, c ∉ W → pad_u dim c U * cleanP dim W = cleanP dim W * pad_u dim c U
  | [] => fun _ ↦ by simp [cleanP]
  | w :: W => fun hc ↦ by
      have hcw : c ≠ w := fun h ↦ hc (by simp [h])
      have hcW : c ∉ W := fun h ↦ hc (by simp [h])
      rw [cleanP, ← Matrix.mul_assoc, pad_u_disjoint_comm' dim c w U proj0 hcw, Matrix.mul_assoc,
        cleanP_comm_pad U W hcW, Matrix.mul_assoc]

theorem cleanP_comm_comMat (C : BaseCom dim) (hmf : MeasFree C) :
    ∀ W : List Nat, (∀ w ∈ W, w ∉ C.leafWires) → comMat C * cleanP dim W = cleanP dim W * comMat C
  | [] => fun _ ↦ by simp [cleanP]
  | w :: W => fun hfr ↦ by
      have hw : w ∉ C.leafWires := hfr w (by simp)
      rw [cleanP, ← Matrix.mul_assoc, ← pad_u_comm_comMat proj0 C hmf hw, Matrix.mul_assoc,
        cleanP_comm_comMat C hmf W (fun v hv ↦ hfr v (by simp [hv])), Matrix.mul_assoc]

/-! ## Agreement on the clean subspace -/

/-- `M` and `N` agree on every state clean on `W`. -/
def AgreeOn (W : List Nat) (M N : Square dim) : Prop := M * cleanP dim W = N * cleanP dim W

theorem agreeOn_refl (W : List Nat) (M : Square dim) : AgreeOn W M M := rfl

theorem agreeOn_of_eq {W : List Nat} {M N : Square dim} (h : M = N) : AgreeOn W M N := by
  rw [h]; rfl

/-- ★ **Agreement from the basis.** -/
theorem agreeOn_of_basis {W : List Nat} (hW : ∀ w ∈ W, w < dim) {M N : Square dim}
    (h : ∀ f, CleanF W f → M * f_to_vec dim f = N * f_to_vec dim f) : AgreeOn W M N := by
  apply FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action
  intro f
  by_cases hf : CleanF W f
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, cleanP_clean hW hf]
    exact h f hf
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, cleanP_dirty hW hf, Matrix.mul_zero, Matrix.mul_zero]

/-- ★ **Sequencing.**  If the first factor's reference commutes with `Π_W` (it neither touches
`W` nor dirties it), agreement composes. -/
theorem agreeOn_mul {W : List Nat} {X' NX Y' NY : Square dim} (h1 : AgreeOn W X' NX)
    (h2 : AgreeOn W Y' NY) (hc : NX * cleanP dim W = cleanP dim W * NX) :
    AgreeOn W (Y' * X') (NY * NX) := by
  unfold AgreeOn at *
  rw [Matrix.mul_assoc, h1, hc, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← hc,
    ← Matrix.mul_assoc]

/-! ## The frame of a control -/

/-- `|0⟩⟨0|_c + |1⟩⟨1|_c · M`. -/
noncomputable def frameM (dim c : Nat) (M : Square dim) : Square dim :=
  pad_u dim c proj0 + pad_u dim c proj1 * M

theorem frameM_comm_cleanP {c : Nat} {W : List Nat} {M : Square dim} (hc : c ∉ W)
    (hM : M * cleanP dim W = cleanP dim W * M) :
    frameM dim c M * cleanP dim W = cleanP dim W * frameM dim c M := by
  unfold frameM
  rw [Matrix.add_mul, Matrix.mul_add, cleanP_comm_pad proj0 W hc, Matrix.mul_assoc, hM,
    ← Matrix.mul_assoc, cleanP_comm_pad proj1 W hc, Matrix.mul_assoc]

theorem frameM_one {c : Nat} (hc : c < dim) : frameM dim c (1 : Square dim) = 1 := by
  unfold frameM
  rw [Matrix.mul_one, padq_p0_add_p1 hc]

/-- The frame of a sequence is the product of the frames, the later body being fresh at `c`. -/
theorem frameM_mul {c : Nat} (X Y : BaseCom dim) (hmf : MeasFree Y) (hfr : c ∉ Y.leafWires) :
    frameM dim c (comMat Y * comMat X) = frameM dim c (comMat Y) * frameM dim c (comMat X) :=
  (proj_decomp_mul (comMat X) (comMat Y) (pad_u_comm_comMat proj0 Y hmf hfr)
    (pad_u_comm_comMat proj1 Y hmf hfr)).symm

/-! ## Channels -/

/-- A density matrix supported on the states clean on `W`. -/
def Clean (W : List Nat) (ρ : Square dim) : Prop := cleanP dim W * ρ * cleanP dim W = ρ

/-- ★ **Agreement on `W` is equality of the conjugation channels on clean states.** -/
theorem conj_agree {W : List Nat} {M N ρ : Square dim} (h : AgreeOn W M N) (hρ : Clean W ρ) :
    M * ρ * Mᴴ = N * ρ * Nᴴ := by
  unfold Clean at hρ
  unfold AgreeOn at h
  have e : ∀ K : Square dim, K * ρ * Kᴴ = (K * cleanP dim W) * ρ * (K * cleanP dim W)ᴴ := by
    intro K
    rw [Matrix.conjTranspose_mul, cleanP_herm]
    conv_lhs => rw [← hρ]
    simp only [Matrix.mul_assoc]
  rw [e M, e N, h]

/-- A reference commuting with `Π_W` keeps a clean state clean. -/
theorem clean_conj {W : List Nat} {N ρ : Square dim} (hc : N * cleanP dim W = cleanP dim W * N)
    (hρ : Clean W ρ) : Clean W (N * ρ * Nᴴ) := by
  unfold Clean at *
  have hc' : cleanP dim W * Nᴴ = Nᴴ * cleanP dim W := by
    have := congrArg Matrix.conjTranspose hc
    simpa [Matrix.conjTranspose_mul, cleanP_herm] using this
  calc cleanP dim W * (N * ρ * Nᴴ) * cleanP dim W
      = (cleanP dim W * N) * ρ * (Nᴴ * cleanP dim W) := by simp only [Matrix.mul_assoc]
    _ = N * (cleanP dim W * ρ * cleanP dim W) * Nᴴ := by
        rw [← hc, ← hc']; simp only [Matrix.mul_assoc]
    _ = N * ρ * Nᴴ := by rw [hρ]

end FormalRV.Descent.Passes.P2bContract
