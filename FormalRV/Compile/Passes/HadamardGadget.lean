import FormalRV.Compile.Passes.Fuse.FusionAlgebra

/-!
# The `H` gadget (`fuse-h`)

R1's `lower_h` applies `H` to a data qubit `q` through one logical-ancilla block `x`: `|+⟩_x`, the
surgeries `M(X_q Z_x)` (outcome `a`) and `M(Z_q)` (`b`), the frame `X_q^b`, the surgery
`M(X_x X_q)` (`c`), the readout of `Z_x` (`e`), then the frames `X_q^(a ⊕ e)` and `Z_q^(b ⊕ c)`.
On every branch this is `± ¼ · √2 H_q |e⟩_x` (`had_op`), so on densities `1/32 · √2H (|e⟩⟨e|_x ⊗
reset ρ) √2H†`.  (R1 writes each parity as one frame with two selectors, which the `.qec`
semantics reads as a conjunction; the verified pass writes two frames.)

The identity is on two wires: `wire2 n y x M` is the `4 × 4` matrix `M` on the wires `y x`, the
identity elsewhere; two-wire operators multiply as their matrices (`wire2_mul`), and a
single-wire operator is a Kronecker product (`wireOp_eq_wire2_left`, `_right`).  The `4 × 4`
identity (`hgadget4`) is checked entry by entry on the sixteen branches.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix FormalRV.Compile.Passes.WireView

variable {n : Nat}

/-- An operator on the two wires `y x`, a `4 × 4` matrix indexed by `(bit y, bit x)`, the
identity elsewhere. -/
def wire2 (n : Nat) (y x : Fin n) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun i j ↦ if ∀ v, v ≠ y → v ≠ x → bits i v = bits j v then
    M (bits i y, bits i x) (bits j y, bits j x) else 0

theorem filter_agree2 {y x : Fin n} (hyx : y ≠ x) (b : Bits n) :
    Finset.univ.filter (fun c : Bits n ↦ ∀ v, v ≠ y → v ≠ x → b v = c v) =
      Finset.univ.image (fun p : Fin 2 × Fin 2 ↦ Function.update (Function.update b y p.1) x
      p.2) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
  constructor
  · intro h
    refine ⟨c y, c x, funext fun v ↦ ?_⟩
    by_cases hvx : v = x
    · subst hvx; simp
    · rw [Function.update_of_ne hvx]
      by_cases hvy : v = y
      · subst hvy; simp
      · rw [Function.update_of_ne hvy]; exact h v hvy hvx
  · rintro ⟨p, q, rfl⟩ v hvy hvx
    rw [Function.update_of_ne hvx, Function.update_of_ne hvy]

theorem update2_injective {y x : Fin n} (hyx : y ≠ x) (b : Bits n) :
    Function.Injective (fun p : Fin 2 × Fin 2 ↦ Function.update (Function.update b y p.1) x
    p.2) := by
  intro p q h
  have hx := congrFun h x
  have hy := congrFun h y
  simp only [Function.update_self] at hx
  simp only [Function.update_of_ne hyx, Function.update_self] at hy
  exact Prod.ext hy hx

/-- **Two-wire operators multiply as their matrices.** -/
theorem wire2_mul {y x : Fin n} (hyx : y ≠ x) (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    wire2 n y x M * wire2 n y x N = wire2 n y x (M * N) := by
  ext i j
  rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j]
  generalize bits i = bi
  generalize bits j = bj
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp bits.symm (fun k ↦ wire2 n y x M (bits.symm bi) k *
    wire2 n y x N k (bits.symm bj))]
  simp only [wire2, Equiv.apply_symm_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter, filter_agree2 hyx, Finset.sum_image
    (fun a _ b _ h ↦ update2_injective hyx bi h)]
  by_cases hij : ∀ v, v ≠ y → v ≠ x → bi v = bj v
  · rw [ite_eq_left hij, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hag : ∀ v, v ≠ y → v ≠ x →
        Function.update (Function.update bi y p.1) x p.2 v = bj v := by
      intro v hvy hvx
      rw [Function.update_of_ne hvx, Function.update_of_ne hvy]; exact hij v hvy hvx
    rw [ite_eq_left hag]
    simp only [Function.update_self, Function.update_of_ne hyx]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have : ¬ ∀ v, v ≠ y → v ≠ x →
        Function.update (Function.update bi y p.1) x p.2 v = bj v := by
      intro h
      apply hij
      intro v hvy hvx
      have := h v hvy hvx
      rwa [Function.update_of_ne hvx, Function.update_of_ne hvy] at this
    rw [ite_eq_right this, mul_zero]

theorem wire2_add {y x : Fin n} (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    wire2 n y x M + wire2 n y x N = wire2 n y x (M + N) := by
  ext i j; simp only [wire2, Matrix.add_apply]; split <;> simp

theorem wire2_smul {y x : Fin n} (c : ℂ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    c • wire2 n y x M = wire2 n y x (c • M) := by
  ext i j; simp only [wire2, Matrix.smul_apply]; split <;> simp

theorem wireOp_eq_wire2_left {y x : Fin n} (hyx : y ≠ x) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n y U = wire2 n y x (Matrix.kroneckerMap (· * ·) U 1) := by
  ext i j
  simp only [wireOp, wire2, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : ∀ v, v ≠ y → bits i v = bits j v
  · rw [ite_eq_left h, ite_eq_left (fun v hvy _ ↦ h v hvy), ite_eq_left (h x (Ne.symm hyx)),
      mul_one]
  · rw [ite_eq_right h]
    by_cases h2 : ∀ v, v ≠ y → v ≠ x → bits i v = bits j v
    · rw [ite_eq_left h2]
      have : bits i x ≠ bits j x := fun hx ↦ h fun v hvy ↦ by
        by_cases hvx : v = x
        · subst hvx; exact hx
        · exact h2 v hvy hvx
      rw [ite_eq_right this, mul_zero]
    · rw [ite_eq_right h2]

theorem wireOp_eq_wire2_right {y x : Fin n} (hyx : y ≠ x) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n x U = wire2 n y x (Matrix.kroneckerMap (· * ·) 1 U) := by
  ext i j
  simp only [wireOp, wire2, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : ∀ v, v ≠ x → bits i v = bits j v
  · rw [ite_eq_left h, ite_eq_left (fun v _ hvx ↦ h v hvx), ite_eq_left (h y hyx), one_mul]
  · rw [ite_eq_right h]
    by_cases h2 : ∀ v, v ≠ y → v ≠ x → bits i v = bits j v
    · rw [ite_eq_left h2]
      have : bits i y ≠ bits j y := fun hy ↦ h fun v hvx ↦ by
        by_cases hvy : v = y
        · subst hvy; exact hy
        · exact h2 v hvy hvx
      rw [ite_eq_right this, zero_mul]
    · rw [ite_eq_right h2]

theorem one_eq_wire2 {y x : Fin n} (hyx : y ≠ x) :
    (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = wire2 n y x 1 := by
  rw [← wireOp_one n y, wireOp_eq_wire2_left hyx]
  congr 1
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]

open FormalRV.PauliRotation (projHalf)

/-- `U ⊗ V` on the wires `y x`. -/
abbrev k2 (U V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) U V

theorem projHalf_k2 (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (b : Bool) :
    projHalf M b = (2⁻¹ : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • M) := rfl

set_option maxHeartbeats 4000000 in
/-- **The `H` gadget on two wires**: `|+⟩` on `x`, `M(X_q Z_x)`, `M(Z_q)`, `X_q^b`, `M(X_x X_q)`,
`M(Z_x)`, then `X_q^(a ⊕ e)` and `Z_q^(b ⊕ c)`, is `± ¼ · (√2 H ⊗ |e⟩)` on every branch. -/
theorem hgadget4 (a b c e : Bool) :
    (if xor b c then k2 (FormalRV.BQCode.Pauli.Z).toMatrix 1 else 1) *
      ((if xor a e then k2 (FormalRV.BQCode.Pauli.X).toMatrix 1 else 1) *
        (projHalf (k2 1 (FormalRV.BQCode.Pauli.Z).toMatrix) e *
          (projHalf (k2 (FormalRV.BQCode.Pauli.X).toMatrix (FormalRV.BQCode.Pauli.X).toMatrix) c *
            ((if b then k2 (FormalRV.BQCode.Pauli.X).toMatrix 1 else 1) *
              (projHalf (k2 (FormalRV.BQCode.Pauli.Z).toMatrix 1) b *
                (projHalf (k2 (FormalRV.BQCode.Pauli.X).toMatrix (FormalRV.BQCode.Pauli.Z).toMatrix)
                a * k2 1 (col 1 1))))))) =
    (if c && xor a e then -1 / 4 else 1 / 4 : ℂ) • k2 hMat (ecol e) := by
  rw [pauliZ_eq, pauliX_eq]
  cases a <;> cases b <;> cases c <;> cases e <;>
    (ext ⟨i, j⟩ ⟨k, l⟩
     fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [projHalf, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply, Matrix.one_apply, hMat, col, ecol, Matrix.add_apply,
        Matrix.smul_apply] <;> norm_num)

theorem projHalf_wire2 {y x : Fin n} (hyx : y ≠ x) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (b : Bool) : projHalf (wire2 n y x M) b = wire2 n y x (projHalf M b) := by
  simp only [projHalf]
  rw [one_eq_wire2 hyx, wire2_smul, wire2_add, wire2_smul]

theorem ite_wire2 {y x : Fin n} (hyx : y ≠ x) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (c : Bool) : (if c then wire2 n y x M else 1) = wire2 n y x (if c then M else 1) := by
  cases c
  · simp [one_eq_wire2 hyx]
  · simp

theorem k2_mul_k2 (U V U' V' : Matrix (Fin 2) (Fin 2) ℂ) :
    k2 U V * k2 U' V' = k2 (U * U') (V * V') :=
  (Matrix.mul_kronecker_mul U U' V V').symm

theorem wireOp_mul_wireOp_eq_wire2 {y x : Fin n} (hyx : y ≠ x) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n y U * wireOp n x V = wire2 n y x (k2 U V) := by
  rw [wireOp_eq_wire2_left hyx, wireOp_eq_wire2_right hyx, wire2_mul hyx, k2_mul_k2,
    Matrix.mul_one, Matrix.one_mul]

theorem wireOp_mul_wireOp_eq_wire2' {y x : Fin n} (hyx : y ≠ x) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n x V * wireOp n y U = wire2 n y x (k2 U V) := by
  rw [wireOp_eq_wire2_left hyx, wireOp_eq_wire2_right hyx, wire2_mul hyx, k2_mul_k2,
    Matrix.mul_one, Matrix.one_mul]

/-- **The `H` gadget on the register**: on the data wire `y` and the ancilla wire `x`, the
branch `a b c e` of the gadget, applied to `|0⟩` on `x`, is `± ¼ · √2 H_y |e⟩_x`. -/
theorem had_op {y x : Fin n} (hyx : y ≠ x) (a b c e : Bool) :
    (if xor b c then wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix else 1) *
      ((if xor a e then wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix else 1) *
        (projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e *
          (projHalf (wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix *
              wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) c *
            ((if b then wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix else 1) *
              (projHalf (wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) b *
                (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix *
                    wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a *
                  wireOp n x (col 1 1))))))) =
    (if c && xor a e then -1 / 4 else 1 / 4 : ℂ) •
      (wireOp n y hMat * wireOp n x (ecol e)) := by
  rw [wireOp_mul_wireOp_eq_wire2 hyx, wireOp_mul_wireOp_eq_wire2' hyx,
    wireOp_mul_wireOp_eq_wire2 hyx, wireOp_eq_wire2_left hyx (FormalRV.BQCode.Pauli.Z).toMatrix,
    wireOp_eq_wire2_left hyx (FormalRV.BQCode.Pauli.X).toMatrix,
    wireOp_eq_wire2_right hyx (FormalRV.BQCode.Pauli.Z).toMatrix,
    wireOp_eq_wire2_right hyx (col 1 1)]
  simp only [projHalf_wire2 hyx, ite_wire2 hyx, wire2_mul hyx, wire2_smul]
  exact congrArg (wire2 n y x) (hgadget4 a b c e)

end FormalRV.Compile.Passes.Fusion
