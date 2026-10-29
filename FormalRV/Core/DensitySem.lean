import FormalRV.Core.UnitaryOps
import FormalRV.Core.UComUnitary
import FormalRV.Core.PadAction

/-!
# Density-matrix semantics for `Com`

This module is a Lean translation of `SQIR/SQIR/DensitySem.v`: where `NDSem` gives non-deterministic
semantics, it interprets each `BaseCom` program deterministically as a `Superoperator` on `DensityMat`
matrices via `c_eval` (`ρ ↦ U ρ U†` for a unitary, a sum over both projector branches for a measurement).
It defines the equivalence `c_equiv` (notation `⩮`) with reflexivity, symmetry, transitivity, `useq`
associativity and congruence, the bridge `c_equiv_of_uc_equiv` from unitary equivalence, and the
`embedU` lemmas `c_equiv_useq_embedU_embedU`, `c_equiv_useq_embedU_left`, `c_equiv_useq_embedU_ID_l` and
`c_equiv_useq_embedU_X_X`. It also defines `measure`, proves that `c_eval` is linear (`c_eval_add`,
`c_eval_smul`, `c_eval_finset_sum` and relatives), and proves `c_eval_meas_same`: a measurement with
identical branches applies that branch to the measure-and-forget output. On pure states it gives the
outer-product forms `outer_smul` and `outer_of_mul`, and a measurement of one pure state or of a sum of
two (`c_eval_meas_pure1`, `c_eval_meas_pure2`).
-/

namespace FormalRV.Framework

/-- A density matrix on a `dim`-qubit system: `2^dim × 2^dim` complex,
    Hermitian, positive semi-definite, trace 1. We don't enforce the
    physical constraints in the type; just use `Square dim`. -/
abbrev DensityMat (dim : Nat) := Square dim

/-- A superoperator: a linear map between density matrices. We model it
    as a plain function for now (not enforcing complete positivity in the
    type). -/
abbrev Superoperator (dim : Nat) := DensityMat dim → DensityMat dim

/-- A padded sandwich collapses to the padded products. -/
theorem pad_sandwich (dim w : Nat) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMat dim) :
    pad_u dim w A * (pad_u dim w B * ρ * pad_u dim w C) * pad_u dim w D
      = pad_u dim w (A * B) * ρ * pad_u dim w (C * D) := by
  rw [← pad_u_mul_pad_u dim w B A, ← pad_u_mul_pad_u dim w D C]
  simp only [Matrix.mul_assoc]

namespace BaseCom
open BaseUCom

/-- Density-matrix semantics for `Com`. Each program is a superoperator.
    For unitary `u`: ρ ↦ U ρ U†.
    For measurement: ρ ↦ P₀ ρ P₀† + P₁ ρ P₁† (sum over outcomes), with
    each branch's program applied conditionally.

    SQIR/DensitySem.v line ~22. -/
noncomputable def c_eval {dim : Nat} : BaseCom dim → Superoperator dim
  | Com.cskip            => fun ρ => ρ
  | Com.embedU u         => fun ρ => uc_eval u * ρ * (uc_eval u).conjTranspose
  | Com.useq c₁ c₂       => fun ρ => c_eval c₂ (c_eval c₁ ρ)
  | Com.meas n c₁ c₂     => fun ρ =>
      let p₀ := proj n dim false
      let p₁ := proj n dim true
      c_eval c₁ (p₁ * ρ * p₁.conjTranspose) + c_eval c₂ (p₀ * ρ * p₀.conjTranspose)

/-- `Com` equivalence under the density-matrix semantics. -/
def c_equiv {dim : Nat} (c₁ c₂ : BaseCom dim) : Prop :=
  c_eval c₁ = c_eval c₂

scoped infix:50 " ⩮ " => c_equiv

theorem c_equiv_refl {dim : Nat} (c : BaseCom dim) : c_equiv c c := rfl

theorem c_equiv_sym {dim : Nat} {c₁ c₂ : BaseCom dim} :
    c_equiv c₁ c₂ → c_equiv c₂ c₁ := fun h => h.symm

theorem c_equiv_trans {dim : Nat} {c₁ c₂ c₃ : BaseCom dim} :
    c_equiv c₁ c₂ → c_equiv c₂ c₃ → c_equiv c₁ c₃ := fun h₁ h₂ => h₁.trans h₂

/-- `useq` associativity for `Com` (density-matrix version). -/
theorem c_useq_assoc {dim : Nat} (c₁ c₂ c₃ : BaseCom dim) :
    c_equiv (Com.useq (Com.useq c₁ c₂) c₃) (Com.useq c₁ (Com.useq c₂ c₃)) := by
  funext ρ
  simp [c_eval]

/-- `useq` left-associativity (reverse direction): `c₁;(c₂;c₃) ≡ (c₁;c₂);c₃`.
    Direct corollary of `c_useq_assoc` via `c_equiv_sym`. -/
theorem c_useq_assoc_l {dim : Nat} (c₁ c₂ c₃ : BaseCom dim) :
    c_equiv (Com.useq c₁ (Com.useq c₂ c₃)) (Com.useq (Com.useq c₁ c₂) c₃) :=
  c_equiv_sym (c_useq_assoc c₁ c₂ c₃)

/-- Sequential composition is congruent under `c_equiv`.
    -- SQIR/SQIR/DensitySem.v line 60: seq_congruence. -/
theorem c_useq_congr {dim : Nat} (c₁ c₁' c₂ c₂' : BaseCom dim)
    (h₁ : c_equiv c₁ c₁') (h₂ : c_equiv c₂ c₂') :
    c_equiv (Com.useq c₁ c₂) (Com.useq c₁' c₂') := by
  funext ρ
  show c_eval c₂ (c_eval c₁ ρ) = c_eval c₂' (c_eval c₁' ρ)
  rw [h₁, h₂]

/-- `cskip ; c ≡ c` — left identity of useq under c_equiv. -/
theorem c_cskip_useq {dim : Nat} (c : BaseCom dim) :
    c_equiv (Com.useq Com.cskip c) c := rfl

/-- `c ; cskip ≡ c` — right identity of useq under c_equiv. -/
theorem c_useq_cskip {dim : Nat} (c : BaseCom dim) :
    c_equiv (Com.useq c Com.cskip) c := rfl

/-- Measurement is congruent under `c_equiv` on each branch.
    -- SQIR/SQIR/DensitySem.v: `meas_congruence`. -/
theorem c_meas_congr {dim : Nat} (n : Nat) {c₁ c₁' c₂ c₂' : BaseCom dim}
    (h₁ : c_equiv c₁ c₁') (h₂ : c_equiv c₂ c₂') :
    c_equiv (Com.meas n c₁ c₂) (Com.meas n c₁' c₂') := by
  funext ρ
  show c_eval c₁ _ + c_eval c₂ _ = c_eval c₁' _ + c_eval c₂' _
  rw [h₁, h₂]

/-- `c_eval` on a `useq` runs the first command, then the second.  The proof is `Eq.trans rfl rfl`,
    not `rfl`: `simp` then rewrites with this proof term instead of unfolding `c_eval` definitionally,
    which hands the kernel the whole body and times out on large ones. -/
@[simp] theorem c_eval_useq {dim : Nat} (c₁ c₂ : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq c₁ c₂) ρ = c_eval c₂ (c_eval c₁ ρ) := Eq.trans rfl rfl

/-- Definitional unfolding of `c_eval` on a `meas`. -/
@[simp] theorem c_eval_meas {dim : Nat} (n : Nat) (c₁ c₂ : BaseCom dim)
    (ρ : DensityMat dim) :
    c_eval (Com.meas n c₁ c₂) ρ
      = c_eval c₁ (proj n dim true * ρ * (proj n dim true).conjTranspose)
        + c_eval c₂ (proj n dim false * ρ * (proj n dim false).conjTranspose) := rfl

/-- `c_eval` of a unitary command applied to ρ is U ρ U†. -/
@[simp] theorem c_eval_embedU {dim : Nat} (u : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Com.embedU u) ρ = uc_eval u * ρ * (uc_eval u).conjTranspose := rfl

/-- Bridge from unitary semantics to density semantics: if two unitary
    commands are `UCom.equiv` (have equal `uc_eval`), then their embeddings
    into `Com` are `c_equiv`. The natural lifting of unitary equivalence
    through the density-matrix evolution `ρ ↦ U ρ U†`. -/
theorem c_equiv_of_uc_equiv {dim : Nat} {u₁ u₂ : BaseUCom dim}
    (h : UCom.equiv u₁ u₂) :
    c_equiv (Com.embedU u₁) (Com.embedU u₂) := by
  unfold c_equiv
  funext ρ
  rw [c_eval_embedU, c_eval_embedU, h]

/-- Left-position bridge composition: substituting an equivalent unitary
    in the left position of a useq preserves `c_equiv`. 1-line combination
    of `c_equiv_of_uc_equiv` with `c_useq_congr`. -/
theorem c_equiv_useq_embedU_left {dim : Nat} (c : BaseCom dim)
    {u₁ u₂ : BaseUCom dim} (h : UCom.equiv u₁ u₂) :
    c_equiv (Com.useq (Com.embedU u₁) c) (Com.useq (Com.embedU u₂) c) :=
  c_useq_congr _ _ _ _ (c_equiv_of_uc_equiv h) (c_equiv_refl c)

/-- `embedU(ID q)` is a left-identity of `useq` at the density layer
    (when `q < dim`). The identity unitary acts as the identity on
    density matrices: `1 ρ 1† = ρ`. -/
theorem c_equiv_useq_embedU_ID_l {dim : Nat} (q : Nat) (hq : q < dim)
    (c : BaseCom dim) :
    c_equiv (Com.useq (Com.embedU (BaseUCom.ID q)) c) c := by
  funext ρ
  show c_eval c (uc_eval (BaseUCom.ID q) * ρ * (uc_eval (BaseUCom.ID q)).conjTranspose)
        = c_eval c ρ
  rw [uc_eval_ID_eq_one hq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Sequencing two embedded unitaries is the embedding of their sequence:
    `useq (embedU u₁) (embedU u₂) ⩮ embedU (u₁ ; u₂)`. The fundamental
    "merge" identity for the density layer, derived from matrix
    associativity and `conjTranspose_mul`. -/
theorem c_equiv_useq_embedU_embedU {dim : Nat} (u₁ u₂ : BaseUCom dim) :
    c_equiv (Com.useq (Com.embedU u₁) (Com.embedU u₂))
            (Com.embedU (UCom.seq u₁ u₂)) := by
  funext ρ
  show uc_eval u₂ * (uc_eval u₁ * ρ * (uc_eval u₁).conjTranspose)
        * (uc_eval u₂).conjTranspose
        = (uc_eval u₂ * uc_eval u₁) * ρ * (uc_eval u₂ * uc_eval u₁).conjTranspose
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

/-- Pauli-X involution via seq-merge + bridge. -/
theorem c_equiv_useq_embedU_X_X {dim : Nat} (q : Nat) :
    c_equiv (Com.useq (Com.embedU (BaseUCom.X q : BaseUCom dim))
                      (Com.embedU (BaseUCom.X q)))
            (Com.embedU (BaseUCom.ID q)) :=
  (c_equiv_useq_embedU_embedU _ _).trans (c_equiv_of_uc_equiv (X_X_id q))

/-- `c_eval` of skip is identity.  Proved by `Eq.trans rfl rfl` for the reason given at
    `c_eval_useq`. -/
@[simp] theorem c_eval_skip {dim : Nat} (ρ : DensityMat dim) :
    c_eval (Com.cskip : BaseCom dim) ρ = ρ := Eq.trans rfl rfl

/-- A simple measurement of qubit `n`: measure, discard outcome.
    -- SQIR/SQIR/DensitySem.v: `Definition measure n := meas n SKIP SKIP`. -/
def measure {dim : Nat} (n : Nat) : BaseCom dim := Com.meas n Com.cskip Com.cskip

/-- Density-matrix semantics of measurement: ρ ↦ P₁ ρ P₁† + P₀ ρ P₀†.
    -- SQIR/SQIR/DensitySem.v line 107: c_eval_measure. -/
theorem c_eval_measure {dim : Nat} (n : Nat) (ρ : DensityMat dim) :
    c_eval (measure n : BaseCom dim) ρ
      = proj n dim true * ρ * (proj n dim true).conjTranspose
        + proj n dim false * ρ * (proj n dim false).conjTranspose := rfl

/-- Additivity of `c_eval` in the density matrix: applying c to (ρ₁+ρ₂)
    gives c_eval c ρ₁ + c_eval c ρ₂. Companion to c_eval_smul; together
    they establish c_eval is a linear functional in ρ. -/
theorem c_eval_add {dim : Nat} (c : BaseCom dim) (ρ₁ ρ₂ : DensityMat dim) :
    c_eval c (ρ₁ + ρ₂) = c_eval c ρ₁ + c_eval c ρ₂ := by
  induction c generalizing ρ₁ ρ₂ with
  | cskip => rfl
  | useq c₁ c₂ ih₁ ih₂ =>
      show c_eval c₂ (c_eval c₁ (ρ₁ + ρ₂))
            = c_eval c₂ (c_eval c₁ ρ₁) + c_eval c₂ (c_eval c₁ ρ₂)
      rw [ih₁, ih₂]
  | embedU u =>
      show uc_eval u * (ρ₁ + ρ₂) * (uc_eval u).conjTranspose
            = uc_eval u * ρ₁ * (uc_eval u).conjTranspose
              + uc_eval u * ρ₂ * (uc_eval u).conjTranspose
      rw [Matrix.mul_add, Matrix.add_mul]
  | meas n c₁ c₂ ih₁ ih₂ =>
      show c_eval c₁ (proj n dim true * (ρ₁ + ρ₂) * (proj n dim true).conjTranspose)
            + c_eval c₂ (proj n dim false * (ρ₁ + ρ₂) * (proj n dim false).conjTranspose)
          = (c_eval c₁ (proj n dim true * ρ₁ * (proj n dim true).conjTranspose)
              + c_eval c₂ (proj n dim false * ρ₁ * (proj n dim false).conjTranspose))
            + (c_eval c₁ (proj n dim true * ρ₂ * (proj n dim true).conjTranspose)
              + c_eval c₂ (proj n dim false * ρ₂ * (proj n dim false).conjTranspose))
      rw [Matrix.mul_add, Matrix.add_mul, ih₁,
          Matrix.mul_add, Matrix.add_mul, ih₂]
      abel

/-- Linearity of `c_eval` in the density matrix: scaling ρ by k scales the
    result by k. Holds for every BaseCom (induction over c).
    -- SQIR/SQIR/DensitySem.v line 100: c_eval_scale. -/
theorem c_eval_smul {dim : Nat} (c : BaseCom dim) (k : ℂ) (ρ : DensityMat dim) :
    c_eval c (k • ρ) = k • c_eval c ρ := by
  induction c generalizing ρ with
  | cskip => rfl
  | useq c₁ c₂ ih₁ ih₂ =>
      show c_eval c₂ (c_eval c₁ (k • ρ)) = k • c_eval c₂ (c_eval c₁ ρ)
      rw [ih₁, ih₂]
  | embedU u =>
      show uc_eval u * (k • ρ) * (uc_eval u).conjTranspose
            = k • (uc_eval u * ρ * (uc_eval u).conjTranspose)
      rw [Matrix.mul_smul, Matrix.smul_mul]
  | meas n c₁ c₂ ih₁ ih₂ =>
      show c_eval c₁ (proj n dim true * (k • ρ) * (proj n dim true).conjTranspose)
            + c_eval c₂ (proj n dim false * (k • ρ) * (proj n dim false).conjTranspose)
          = k • (c_eval c₁ (proj n dim true * ρ * (proj n dim true).conjTranspose)
            + c_eval c₂ (proj n dim false * ρ * (proj n dim false).conjTranspose))
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          ih₁, ih₂, smul_add]

/-- Negation passes through `c_eval` (corollary of c_eval_smul with k = -1). -/
theorem c_eval_neg {dim : Nat} (c : BaseCom dim) (ρ : DensityMat dim) :
    c_eval c (-ρ) = -c_eval c ρ := by
  rw [show (-ρ : DensityMat dim) = (-1 : ℂ) • ρ from by rw [neg_smul, one_smul]]
  rw [c_eval_smul, neg_smul, one_smul]

/-- Subtraction passes through `c_eval` (corollary of c_eval_add and c_eval_neg). -/
theorem c_eval_sub {dim : Nat} (c : BaseCom dim) (ρ₁ ρ₂ : DensityMat dim) :
    c_eval c (ρ₁ - ρ₂) = c_eval c ρ₁ - c_eval c ρ₂ := by
  simp only [sub_eq_add_neg]
  rw [c_eval_add, c_eval_neg]

/-- The zero density matrix is preserved by every program.
    -- SQIR/SQIR/DensitySem.v line 93: c_eval_0. -/
theorem c_eval_zero {dim : Nat} (c : BaseCom dim) :
    c_eval c (0 : DensityMat dim) = 0 := by
  induction c with
  | cskip => rfl
  | useq c₁ c₂ ih₁ ih₂ =>
      show c_eval c₂ (c_eval c₁ 0) = 0
      rw [ih₁, ih₂]
  | embedU u =>
      show uc_eval u * 0 * (uc_eval u).conjTranspose = 0
      simp [Matrix.mul_zero, Matrix.zero_mul]
  | meas n c₁ c₂ ih₁ ih₂ =>
      show c_eval c₁ (proj n dim true * 0 * (proj n dim true).conjTranspose)
            + c_eval c₂ (proj n dim false * 0 * (proj n dim false).conjTranspose) = 0
      rw [Matrix.mul_zero, Matrix.zero_mul, ih₁, Matrix.mul_zero, Matrix.zero_mul, ih₂,
          add_zero]

/-- `c_eval` distributes over Finset sums. Generalizes `c_eval_add` to
    arbitrary finite sums via Finset induction. -/
theorem c_eval_finset_sum {dim : Nat} (c : BaseCom dim)
    {α : Type*} (s : Finset α) (f : α → DensityMat dim) :
    c_eval c (∑ i ∈ s, f i) = ∑ i ∈ s, c_eval c (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [c_eval_zero]
  · intro x s hx ih
    rw [Finset.sum_insert hx, c_eval_add, ih, Finset.sum_insert hx]

/-- Measurement with identical branches: when both branches are the same
    command `c`, the projections sum first inside, then `c_eval c` is
    applied — i.e., `c` is unconditionally applied to the measure-and-
    forget channel output. Direct application of `c_eval_add`. -/
theorem c_eval_meas_same {dim : Nat} (n : Nat) (c : BaseCom dim)
    (ρ : DensityMat dim) :
    c_eval (Com.meas n c c) ρ
      = c_eval c (proj n dim true * ρ * (proj n dim true).conjTranspose
                  + proj n dim false * ρ * (proj n dim false).conjTranspose) := by
  show c_eval c _ + c_eval c _ = c_eval c (_ + _)
  exact (c_eval_add c _ _).symm

end BaseCom

/-! ## Pure states -/

section PureStates
open Matrix

/-- A scalar comes out of an outer product as its squared modulus. -/
theorem outer_smul (n : Nat) (c : ℂ) (x : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    (c • x) * (c • x)ᴴ = (c * (starRingEnd ℂ) c) • (x * xᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

/-- A self-adjoint `P` applied to a pure state conjugates its outer product. -/
theorem outer_of_mul (n : Nat) (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hP : Pᴴ = P)
    (x : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    (P * x) * (P * x)ᴴ = P * (x * xᴴ) * P := by
  rw [Matrix.conjTranspose_mul, hP]
  simp only [Matrix.mul_assoc]

namespace BaseCom

/-- A measurement of wire `m` on one pure state: each branch runs on the projected pure state. -/
theorem c_eval_meas_pure1 (n m : Nat) (T E : BaseCom n) (x : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ)
      = c_eval T ((BaseUCom.proj m n true * x) * (BaseUCom.proj m n true * x)ᴴ)
        + c_eval E ((BaseUCom.proj m n false * x) * (BaseUCom.proj m n false * x)ᴴ) := by
  rw [c_eval_meas, BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose,
    ← outer_of_mul n _ (BaseUCom.proj_conjTranspose m n true) x,
    ← outer_of_mul n _ (BaseUCom.proj_conjTranspose m n false) x]

/-- A measurement of wire `m` on a sum of two pure states. -/
theorem c_eval_meas_pure2 (n m : Nat) (T E : BaseCom n) (x y : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ + y * yᴴ)
      = c_eval T ((BaseUCom.proj m n true * x) * (BaseUCom.proj m n true * x)ᴴ
                  + (BaseUCom.proj m n true * y) * (BaseUCom.proj m n true * y)ᴴ)
        + c_eval E ((BaseUCom.proj m n false * x) * (BaseUCom.proj m n false * x)ᴴ
                  + (BaseUCom.proj m n false * y) * (BaseUCom.proj m n false * y)ᴴ) := by
  rw [c_eval_meas, BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
  simp only [Matrix.mul_add, Matrix.add_mul,
    ← outer_of_mul n _ (BaseUCom.proj_conjTranspose m n true),
    ← outer_of_mul n _ (BaseUCom.proj_conjTranspose m n false)]

end BaseCom
end PureStates
end FormalRV.Framework
