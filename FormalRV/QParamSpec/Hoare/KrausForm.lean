import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.Shor.ProgramAdapters.BaseComCPTP
import FormalRV.Verifier.ProofGate
import Mathlib.Analysis.Matrix.Order

/-!
# Kraus form of `c_eval`, its Heisenberg dual, and complete positivity

`c_eval C` is a sum of conjugations `K ρ Kᴴ` over an explicit list of Kraus operators read off
the syntax of `C` (`krausList`): `[1]` for `cskip`, `[U]` for a gate layer, all products for a
sequence, and `K · P_b` for each branch of a measurement.  Three consequences are packaged here:

* `c_eval_pad_two_sided_of_avoids` — a command avoiding wire `w` commutes with *two-sided*
  multiplication by pads on `w` (`A ρ B`, not only `A ρ Aᴴ`);
* `dualOf C P` — the Heisenberg dual, with `tr (P · C ρ) = tr (C†P · ρ)` (`trace_mul_c_eval`);
  it preserves positivity, is unital on a `ComOK` command, is linear, and commutes with every pad
  on an avoided wire;
* `c_eval_gram` / `c_eval_gram_nonneg` — complete positivity in Gram form: the block matrix
  `tr (P · C(ψᵢ ψⱼᴴ))` is positive semidefinite whenever `P` is.

Nothing here is redefined: `c_eval`, `ComAvoids`, `PadComm`, `ComOK` are the shipped ones.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_add c_eval_zero c_eval_smul c_eval_finset_sum)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK)
open Matrix
open scoped ComplexOrder

/-! ## §1  The Kraus list -/

/-- The Kraus operators of a command, read off its syntax. -/
noncomputable def krausList {dim : Nat} : BaseCom dim → List (Square dim)
  | Com.cskip => [1]
  | Com.embedU u => [uc_eval u]
  | Com.useq c₁ c₂ =>
      (krausList c₂).flatMap (fun K₂ => (krausList c₁).map (fun K₁ => K₂ * K₁))
  | Com.meas n c₁ c₂ =>
      (krausList c₁).map (fun K => K * BaseUCom.proj n dim true)
        ++ (krausList c₂).map (fun K => K * BaseUCom.proj n dim false)

/-- `∑ K ρ Kᴴ` over a list of Kraus operators. -/
noncomputable def krausApply {dim : Nat} (ks : List (Square dim)) (ρ : DensityMat dim) :
    DensityMat dim :=
  (ks.map (fun K => K * ρ * Kᴴ)).sum

theorem krausApply_nil {dim : Nat} (ρ : DensityMat dim) : krausApply [] ρ = 0 := rfl

theorem krausApply_cons {dim : Nat} (K : Square dim) (ks : List (Square dim))
    (ρ : DensityMat dim) : krausApply (K :: ks) ρ = K * ρ * Kᴴ + krausApply ks ρ := by
  simp only [krausApply, List.map_cons, List.sum_cons]

theorem krausApply_append {dim : Nat} (ks ks' : List (Square dim)) (ρ : DensityMat dim) :
    krausApply (ks ++ ks') ρ = krausApply ks ρ + krausApply ks' ρ := by
  simp only [krausApply, List.map_append, List.sum_append]

theorem krausApply_map_mul_right {dim : Nat} (ks : List (Square dim)) (P : Square dim)
    (ρ : DensityMat dim) :
    krausApply (ks.map (fun K => K * P)) ρ = krausApply ks (P * ρ * Pᴴ) := by
  induction ks with
  | nil => rfl
  | cons K ks ih =>
    rw [List.map_cons, krausApply_cons, krausApply_cons, ih, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem krausApply_map_mul_left {dim : Nat} (ks : List (Square dim)) (A : Square dim)
    (ρ : DensityMat dim) :
    krausApply (ks.map (fun K => A * K)) ρ = A * krausApply ks ρ * Aᴴ := by
  induction ks with
  | nil => simp [krausApply_nil]
  | cons K ks ih =>
    rw [List.map_cons, krausApply_cons, krausApply_cons, ih, Matrix.conjTranspose_mul,
      Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]

theorem krausApply_flatMap {dim : Nat} (ks₁ ks₂ : List (Square dim)) (ρ : DensityMat dim) :
    krausApply (ks₂.flatMap (fun K₂ => ks₁.map (fun K₁ => K₂ * K₁))) ρ
      = krausApply ks₂ (krausApply ks₁ ρ) := by
  induction ks₂ with
  | nil => rfl
  | cons K₂ t ih =>
    rw [List.flatMap_cons, krausApply_append, krausApply_map_mul_left, krausApply_cons, ih]

/-- ★ **`c_eval` IS its Kraus sum.** -/
theorem c_eval_eq_krausApply {dim : Nat} (C : BaseCom dim) (ρ : DensityMat dim) :
    c_eval C ρ = krausApply (krausList C) ρ := by
  induction C generalizing ρ with
  | cskip =>
    show ρ = krausApply [1] ρ
    simp [krausApply]
  | embedU u =>
    show uc_eval u * ρ * (uc_eval u)ᴴ = krausApply [uc_eval u] ρ
    simp [krausApply]
  | useq c₁ c₂ ih₁ ih₂ =>
    show c_eval c₂ (c_eval c₁ ρ) = _
    rw [ih₁, ih₂]
    simp only [krausList]
    rw [krausApply_flatMap]
  | meas n c₁ c₂ ih₁ ih₂ =>
    show c_eval c₁ (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ)
        + c_eval c₂ (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ) = _
    rw [ih₁, ih₂]
    simp only [krausList]
    rw [krausApply_append, krausApply_map_mul_right, krausApply_map_mul_right]

/-- `c_eval C ρ = ∑ K ∈ ks, K * ρ * Kᴴ` for an explicit list of Kraus matrices. -/
theorem c_eval_kraus {dim : Nat} (C : BaseCom dim) :
    ∃ ks : List (Matrix (Fin (2^dim)) (Fin (2^dim)) ℂ),
      ∀ ρ, c_eval C ρ = (ks.map (fun K => K * ρ * Kᴴ)).sum :=
  ⟨krausList C, fun ρ => c_eval_eq_krausApply C ρ⟩

/-- Complete positivity in Kraus form: every `K ρ Kᴴ` is PSD, so the sum is. -/
theorem krausApply_posSemidef {dim : Nat} (ks : List (Square dim)) {ρ : DensityMat dim}
    (hρ : ρ.PosSemidef) : (krausApply ks ρ).PosSemidef := by
  induction ks with
  | nil => rw [krausApply_nil]; exact Matrix.PosSemidef.zero
  | cons K ks ih => rw [krausApply_cons]; exact (hρ.mul_mul_conjTranspose_same K).add ih

/-- Every Kraus operator of a command avoiding `w` commutes with every pad on `w`. -/
theorem krausList_padComm {dim w : Nat} {C : BaseCom dim} (h : ComAvoids w C) :
    ∀ K ∈ krausList C, PadComm dim w K := by
  induction h with
  | cskip =>
    intro K hK
    simp only [krausList, List.mem_singleton] at hK
    rw [hK]; exact PadComm.one
  | embedU u hu =>
    intro K hK
    simp only [krausList, List.mem_singleton] at hK
    rw [hK]; exact PadComm.uc_eval hu
  | useq h₁ h₂ ih₁ ih₂ =>
    intro K hK
    simp only [krausList, List.mem_flatMap, List.mem_map] at hK
    obtain ⟨K₂, hK₂, K₁, hK₁, rfl⟩ := hK
    exact (ih₂ K₂ hK₂).mul (ih₁ K₁ hK₁)
  | meas n hn h₁ h₂ ih₁ ih₂ =>
    intro K hK
    simp only [krausList, List.mem_append, List.mem_map] at hK
    rcases hK with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
    · exact (ih₁ K' hK').mul (PadComm.proj hn true)
    · exact (ih₂ K' hK').mul (PadComm.proj hn false)

/-! ## §2  Two-sided commutation with pads on an avoided wire -/

/-- Push a two-sided pad multiplication through an `M`-conjugation. -/
theorem PadComm.two_sided {dim w : Nat} {M : Square dim} (h : PadComm dim w M)
    (N N' : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMat dim) :
    M * (pad_u dim w N * ρ * pad_u dim w N') * Mᴴ
      = pad_u dim w N * (M * ρ * Mᴴ) * pad_u dim w N' := by
  have h2 := h.conjTranspose N'
  calc M * (pad_u dim w N * ρ * pad_u dim w N') * Mᴴ
      = (M * pad_u dim w N) * ρ * (pad_u dim w N' * Mᴴ) := by simp only [Matrix.mul_assoc]
    _ = (pad_u dim w N * M) * ρ * (Mᴴ * pad_u dim w N') := by rw [h N, h2]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- ★ **A command avoiding `w` commutes with two-sided multiplication by pads on `w`.** -/
theorem c_eval_pad_two_sided_of_avoids {dim w : Nat} {C : BaseCom dim} (h : ComAvoids w C)
    (N N' : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMat dim) :
    c_eval C (pad_u dim w N * ρ * pad_u dim w N')
      = pad_u dim w N * c_eval C ρ * pad_u dim w N' := by
  induction h generalizing ρ with
  | cskip => rfl
  | embedU u hu =>
    show uc_eval u * (pad_u dim w N * ρ * pad_u dim w N') * (uc_eval u)ᴴ
      = pad_u dim w N * (uc_eval u * ρ * (uc_eval u)ᴴ) * pad_u dim w N'
    exact (PadComm.uc_eval hu).two_sided N N' ρ
  | useq h₁ h₂ ih₁ ih₂ =>
    show c_eval _ (c_eval _ (pad_u dim w N * ρ * pad_u dim w N'))
      = pad_u dim w N * c_eval _ (c_eval _ ρ) * pad_u dim w N'
    rw [ih₁, ih₂]
  | meas n hn h₁ h₂ ih₁ ih₂ =>
    show c_eval _ (BaseUCom.proj n dim true * (pad_u dim w N * ρ * pad_u dim w N')
          * (BaseUCom.proj n dim true)ᴴ)
        + c_eval _ (BaseUCom.proj n dim false * (pad_u dim w N * ρ * pad_u dim w N')
          * (BaseUCom.proj n dim false)ᴴ)
      = pad_u dim w N * (c_eval _ (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ)
          + c_eval _ (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ))
        * pad_u dim w N'
    rw [(PadComm.proj hn true).two_sided, (PadComm.proj hn false).two_sided, ih₁, ih₂,
      Matrix.mul_add, Matrix.add_mul]

/-! ## §3  The Heisenberg dual -/

/-- `C† P`: the Heisenberg-picture image of an observable `P`, defined by recursion on the
syntax so that `tr (P · C ρ) = tr (C†P · ρ)` (`trace_mul_c_eval`). -/
noncomputable def dualOf {dim : Nat} : BaseCom dim → Square dim → Square dim
  | Com.cskip, P => P
  | Com.embedU u, P => (uc_eval u)ᴴ * P * uc_eval u
  | Com.useq c₁ c₂, P => dualOf c₁ (dualOf c₂ P)
  | Com.meas n c₁ c₂, P =>
      (BaseUCom.proj n dim true)ᴴ * dualOf c₁ P * BaseUCom.proj n dim true
        + (BaseUCom.proj n dim false)ᴴ * dualOf c₂ P * BaseUCom.proj n dim false

private theorem trace_conj_swap {dim : Nat} (P A ρ : Square dim) :
    Matrix.trace (P * (A * ρ * Aᴴ)) = Matrix.trace (Aᴴ * P * A * ρ) := by
  calc Matrix.trace (P * (A * ρ * Aᴴ))
      = Matrix.trace ((P * A * ρ) * Aᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Aᴴ * (P * A * ρ)) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- ★ **The duality identity** `tr (P · C ρ) = tr (C†P · ρ)`. -/
theorem trace_mul_c_eval {dim : Nat} (C : BaseCom dim) (P : Square dim) (ρ : DensityMat dim) :
    Matrix.trace (P * c_eval C ρ) = Matrix.trace (dualOf C P * ρ) := by
  induction C generalizing P ρ with
  | cskip => rfl
  | embedU u =>
    show Matrix.trace (P * (uc_eval u * ρ * (uc_eval u)ᴴ))
      = Matrix.trace ((uc_eval u)ᴴ * P * uc_eval u * ρ)
    exact trace_conj_swap P (uc_eval u) ρ
  | useq c₁ c₂ ih₁ ih₂ =>
    show Matrix.trace (P * c_eval c₂ (c_eval c₁ ρ)) = Matrix.trace (dualOf c₁ (dualOf c₂ P) * ρ)
    rw [ih₂, ih₁]
  | meas n c₁ c₂ ih₁ ih₂ =>
    show Matrix.trace (P * (c_eval c₁ (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ)
          + c_eval c₂ (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ)))
      = Matrix.trace (((BaseUCom.proj n dim true)ᴴ * dualOf c₁ P * BaseUCom.proj n dim true
          + (BaseUCom.proj n dim false)ᴴ * dualOf c₂ P * BaseUCom.proj n dim false) * ρ)
    rw [Matrix.mul_add, Matrix.trace_add, ih₁, ih₂, trace_conj_swap, trace_conj_swap,
      Matrix.add_mul, Matrix.trace_add]

/-- The dual of a PSD observable is PSD (complete positivity, Heisenberg side). -/
theorem dualOf_posSemidef {dim : Nat} (C : BaseCom dim) {P : Square dim} (hP : P.PosSemidef) :
    (dualOf C P).PosSemidef := by
  induction C generalizing P with
  | cskip => exact hP
  | embedU u =>
    show ((uc_eval u)ᴴ * P * uc_eval u).PosSemidef
    exact hP.conjTranspose_mul_mul_same (uc_eval u)
  | useq c₁ c₂ ih₁ ih₂ =>
    show (dualOf c₁ (dualOf c₂ P)).PosSemidef
    exact ih₁ (ih₂ hP)
  | meas n c₁ c₂ ih₁ ih₂ =>
    show ((BaseUCom.proj n dim true)ᴴ * dualOf c₁ P * BaseUCom.proj n dim true
        + (BaseUCom.proj n dim false)ᴴ * dualOf c₂ P * BaseUCom.proj n dim false).PosSemidef
    exact ((ih₁ hP).conjTranspose_mul_mul_same _).add ((ih₂ hP).conjTranspose_mul_mul_same _)

/-- The dual is linear: it distributes over subtraction. -/
theorem dualOf_sub {dim : Nat} (C : BaseCom dim) (P Q : Square dim) :
    dualOf C (P - Q) = dualOf C P - dualOf C Q := by
  induction C generalizing P Q with
  | cskip => rfl
  | embedU u =>
    simp only [dualOf]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  | useq c₁ c₂ ih₁ ih₂ =>
    simp only [dualOf]
    rw [ih₂, ih₁]
  | meas n c₁ c₂ ih₁ ih₂ =>
    simp only [dualOf]
    rw [ih₁, ih₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
    abel

/-- ★ **A well-formed command is unital in the Heisenberg picture:** `C† 1 = 1`.  This is trace
preservation restated (`c_eval_trace_preserving`), and it spends `n < dim` in the same place. -/
theorem dualOf_one {dim : Nat} {C : BaseCom dim} (h : ComOK C) : dualOf C 1 = 1 := by
  induction h with
  | cskip => rfl
  | @embedU u hu =>
    simp only [dualOf]
    rw [Matrix.mul_one, uc_eval_unitary_of_wellTyped u hu]
  | @useq c₁ c₂ _ _ ih₁ ih₂ =>
    simp only [dualOf]
    rw [ih₂, ih₁]
  | @meas n c₁ c₂ hn _ _ ih₁ ih₂ =>
    simp only [dualOf]
    rw [ih₁, ih₂, Matrix.mul_one, Matrix.mul_one, BaseUCom.proj_conjTranspose,
      BaseUCom.proj_conjTranspose, BaseUCom.proj_mul_proj, BaseUCom.proj_mul_proj,
      BaseUCom.proj_true_add_proj_false n dim hn]

/-- The dual of a command avoiding `w` keeps commutation with every pad on `w`. -/
theorem dualOf_padComm {dim w : Nat} {C : BaseCom dim} (h : ComAvoids w C) {P : Square dim}
    (hP : PadComm dim w P) : PadComm dim w (dualOf C P) := by
  induction h generalizing P with
  | cskip => exact hP
  | embedU u hu =>
    simp only [dualOf]
    exact ((PadComm.uc_eval hu).conjTranspose.mul hP).mul (PadComm.uc_eval hu)
  | useq h₁ h₂ ih₁ ih₂ =>
    simp only [dualOf]
    exact ih₁ (ih₂ hP)
  | meas n hn h₁ h₂ ih₁ ih₂ =>
    simp only [dualOf]
    exact (((PadComm.proj hn true).conjTranspose.mul (ih₁ hP)).mul (PadComm.proj hn true)).add
      (((PadComm.proj hn false).conjTranspose.mul (ih₂ hP)).mul (PadComm.proj hn false))

/-! ## §4  Complete positivity in Gram form -/

/-- `tr (E · v vᴴ) = vᴴ E v`, spelled as a dot product on the column's entries. -/
theorem trace_mul_outer_eq_dotProduct {N : Type} [Fintype N] (E : Matrix N N ℂ)
    (v : Matrix N (Fin 1) ℂ) :
    Matrix.trace (E * (v * vᴴ)) = star (fun i => v i 0) ⬝ᵥ (E *ᵥ fun i => v i 0) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_one, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

/-- ★ **A PSD matrix with `tr (A · v vᴴ) = 0` annihilates `v`.** -/
theorem mul_col_eq_zero_of_trace_eq_zero {N : Type} [Fintype N] {A : Matrix N N ℂ}
    (hA : A.PosSemidef) (v : Matrix N (Fin 1) ℂ) (h : Matrix.trace (A * (v * vᴴ)) = 0) :
    A * v = 0 := by
  rw [trace_mul_outer_eq_dotProduct] at h
  have h2 := (hA.dotProduct_mulVec_zero_iff _).mp h
  ext i j
  have hi := congrFun h2 i
  fin_cases j
  simp only [Matrix.mulVec, dotProduct] at hi
  simpa [Matrix.mul_apply] using hi

/-- `tr (P · C(v vᴴ)) = vᴴ (C†P) v`. -/
theorem trace_mul_c_eval_col {dim : Nat} (C : BaseCom dim) (P : Square dim)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    Matrix.trace (P * c_eval C (v * vᴴ))
      = star (fun i => v i 0) ⬝ᵥ (dualOf C P *ᵥ fun i => v i 0) := by
  rw [trace_mul_c_eval, trace_mul_outer_eq_dotProduct]

/-- Positivity of `tr (P · C(v vᴴ))` for PSD `P` — one diagonal Gram entry. -/
theorem trace_mul_c_eval_col_nonneg {dim : Nat} (C : BaseCom dim) {P : Square dim}
    (hP : P.PosSemidef) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    0 ≤ Matrix.trace (P * c_eval C (v * vᴴ)) := by
  rw [trace_mul_c_eval_col]
  exact (dualOf_posSemidef C hP).dotProduct_mulVec_nonneg _

/-- The Gram expansion of a superposition: `tr (P · C(ψψᴴ))` for `ψ = ∑ xᵢ ψᵢ`. -/
theorem c_eval_gram {dim : Nat} {ι : Type} [Fintype ι] (C : BaseCom dim) (P : Square dim)
    (ψ : ι → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (x : ι → ℂ) :
    Matrix.trace (P * c_eval C ((∑ i, x i • ψ i) * (∑ i, x i • ψ i)ᴴ))
      = ∑ i, ∑ j, x i * star (x j) * Matrix.trace (P * c_eval C (ψ i * (ψ j)ᴴ)) := by
  have hexp : (∑ i, x i • ψ i) * (∑ i, x i • ψ i)ᴴ
      = ∑ i, ∑ j, (x i * star (x j)) • (ψ i * (ψ j)ᴴ) := by
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hexp, c_eval_finset_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [c_eval_finset_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [c_eval_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- ★ **COMPLETE POSITIVITY, GRAM FORM.**  For PSD `P` and any finite family `ψ`, the block
matrix `tr (P · C(ψᵢ ψⱼᴴ))` is positive semidefinite: every quadratic form in it is `≥ 0`. -/
theorem c_eval_gram_nonneg {dim : Nat} {ι : Type} [Fintype ι] (C : BaseCom dim) {P : Square dim}
    (hP : P.PosSemidef) (ψ : ι → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (x : ι → ℂ) :
    0 ≤ ∑ i, ∑ j, x i * star (x j) * Matrix.trace (P * c_eval C (ψ i * (ψ j)ᴴ)) := by
  rw [← c_eval_gram]
  exact trace_mul_c_eval_col_nonneg C hP _

#verify_clean c_eval_eq_krausApply
#verify_clean c_eval_kraus
#verify_clean krausApply_posSemidef
#verify_clean krausList_padComm
#verify_clean PadComm.two_sided
#verify_clean c_eval_pad_two_sided_of_avoids
#verify_clean trace_mul_c_eval
#verify_clean dualOf_posSemidef
#verify_clean dualOf_sub
#verify_clean dualOf_one
#verify_clean dualOf_padComm
#verify_clean trace_mul_outer_eq_dotProduct
#verify_clean mul_col_eq_zero_of_trace_eq_zero
#verify_clean trace_mul_c_eval_col
#verify_clean trace_mul_c_eval_col_nonneg
#verify_clean c_eval_gram
#verify_clean c_eval_gram_nonneg

end FormalRV.QParamSpec.Hoare
