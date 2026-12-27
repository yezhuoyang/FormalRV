import FormalRV.Compile.Passes.WireView
import FormalRV.PauliRotation.Compiler.ToPPM.TBlock

/-!
# The algebra of the fusions

The fusion templates (docs §8.11) replace a source pattern by a different target block.  Each
needs an identity saying that both implement the same operator on the data, up to a scalar on
every branch.  The identities here are about operators on `n` wires built from Pauli products
and single-wire operators; they never expand a `2 ^ n` matrix.

* `J y P A B`: the operator acting as `A` on the wire `y` where the involution `P` (off `y`) is
  `+1`, and as `B` where it is `-1` (§1).  Products, sums and scalars go componentwise
  (`J_mul`), so a measurement of `P ⊗ U_y` is `J y P (proj U) (proj (-U))`.
* `quad A B c`: `c₀ + c₁ A + c₂ B + c₃ AB` for commuting involutions (§2), multiplied in the group
  algebra of `ℤ₂ × ℤ₂` (`quad_mul`).  Every identity between the two data axes of a `CX` reduces
  to arithmetic on four coefficients.
* `inject_op` (§3): a `|Y+⟩` injection on any Pauli-product axis `P` (prepare the port, measure
  `P Z_y` and `X_y`, apply `P` once per outcome and once more with the unconditional frame) is
  `injAmp a b · (Π₊ + injPhase u · Π₋)` on the data, with the port left in `|±⟩`.
  `QuarterRotChannel` proves the single-qubit `Z` axis; this is the general axis.
* `injections_cx` (§4): ppmc's three injections, on `Z_c X_t`, `Z_c` and `X_t`, compose to
  `Π₊(Z_c) + Π₋(Z_c) X_t`, the `CX`, exactly.
* `surgery_expand`, `surgery_cx` (§5): the lattice-surgery `CX` (`|+⟩_x`, `M(Z_c Z_x) = a`,
  `M(X_x X_t) = b`, `M(Z_x) = e`) with its frames `Z_c^b X_t^(a ⊕ e)` is `± ½ CX` on every branch,
  the ancilla left in `|e⟩`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix
open FormalRV.Compile.Passes.WireView

/-! ## §1. A Pauli product and one wire -/

theorem wireOp_mul_same (n : Nat) (w : Fin n) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n w U * wireOp n w V = wireOp n w (U * V) := by
  ext i j
  rw [← bits.symm_apply_apply i, ← bits.symm_apply_apply j]
  generalize bits i = x
  generalize bits j = y
  rw [Matrix.mul_apply, sum_wireOp_left w U x]
  simp only [wireOp, Equiv.apply_symm_apply, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases h : ∀ v, v ≠ w → x v = y v
  · rw [ite_eq_left h]
    have h0 : ∀ c : Fin 2, (∀ v, v ≠ w → Function.update x w c v = y v) := fun c v hv ↦ by
      rw [Function.update_of_ne hv]; exact h v hv
    rw [ite_eq_left (h0 0), ite_eq_left (h0 1)]
    simp only [Function.update_self]
  · rw [ite_eq_right h]
    have h0 : ∀ c : Fin 2, ¬ (∀ v, v ≠ w → Function.update x w c v = y v) := fun c h2 ↦
      h (fun v hv ↦ by have := h2 v hv; rwa [Function.update_of_ne hv] at this)
    rw [ite_eq_right (h0 0), ite_eq_right (h0 1)]
    simp

theorem wireOp_add (n : Nat) (w : Fin n) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n w (U + V) = wireOp n w U + wireOp n w V := by
  ext i j
  simp only [wireOp, Matrix.add_apply]
  split <;> simp

theorem wireOp_smul (n : Nat) (w : Fin n) (c : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n w (c • U) = c • wireOp n w U := by
  ext i j
  simp only [wireOp, Matrix.smul_apply, smul_eq_mul]
  split <;> simp

theorem wireOp_one (n : Nat) (w : Fin n) : wireOp n w 1 = 1 := by
  ext i j
  simp only [wireOp, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij]
    split
    · rename_i h
      rw [ite_eq_right]
      intro hw
      apply hij
      apply bits.injective
      funext v
      by_cases hv : v = w
      · subst hv; exact hw
      · exact h v hv
    · rfl

section eigen

variable {n : Nat} (y : Fin n) (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

/-- The projector on `P = +1`. -/
noncomputable def eigP : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (1 / 2 : ℂ) • (1 + P)

/-- The projector on `P = -1`. -/
noncomputable def eigM : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (1 / 2 : ℂ) • (1 - P)

/-- `A` on the wire `y` where `P = +1`, and `B` where `P = -1`. -/
noncomputable def J (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  eigP P * wireOp n y A + eigM P * wireOp n y B

variable {P}

theorem eigP_idem (hP : P * P = 1) : eigP P * eigP P = eigP P := by
  simp only [eigP, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hP]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem eigM_idem (hP : P * P = 1) : eigM P * eigM P = eigM P := by
  simp only [eigM, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, hP]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem eigP_eigM (hP : P * P = 1) : eigP P * eigM P = 0 := by
  simp only [eigP, eigM, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hP]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Matrix.zero_apply]
  ring

theorem eigM_eigP (hP : P * P = 1) : eigM P * eigP P = 0 := by
  simp only [eigP, eigM, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, hP]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Matrix.zero_apply]
  ring

theorem eigP_add_eigM : eigP P + eigM P = 1 := by
  ext i j
  simp only [eigP, eigM, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem eigP_sub_eigM : eigP P - eigM P = P := by
  ext i j
  simp only [eigP, eigM, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem wireOp_eigP (hPy : OffWire n y P) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n y A * eigP P = eigP P * wireOp n y A := by
  simp only [eigP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, hPy A]

theorem wireOp_eigM (hPy : OffWire n y P) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n y A * eigM P = eigM P * wireOp n y A := by
  simp only [eigM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, hPy A]

/-- **Products go componentwise.** -/
theorem J_mul (hP : P * P = 1) (hPy : OffWire n y P) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    J y P A B * J y P C D = J y P (A * C) (B * D) := by
  have ha := wireOp_eigP y hPy A
  have hb := wireOp_eigP y hPy B
  have ha' := wireOp_eigM y hPy A
  have hb' := wireOp_eigM y hPy B
  simp only [J]
  calc (eigP P * wireOp n y A + eigM P * wireOp n y B) *
        (eigP P * wireOp n y C + eigM P * wireOp n y D)
      = eigP P * (wireOp n y A * eigP P) * wireOp n y C +
          eigP P * (wireOp n y A * eigM P) * wireOp n y D +
        eigM P * (wireOp n y B * eigP P) * wireOp n y C +
          eigM P * (wireOp n y B * eigM P) * wireOp n y D := by
        noncomm_ring
    _ = (eigP P * eigP P) * (wireOp n y A * wireOp n y C) +
          (eigP P * eigM P) * (wireOp n y A * wireOp n y D) +
        (eigM P * eigP P) * (wireOp n y B * wireOp n y C) +
          (eigM P * eigM P) * (wireOp n y B * wireOp n y D) := by
        rw [ha, ha', hb, hb']; noncomm_ring
    _ = eigP P * wireOp n y (A * C) + eigM P * wireOp n y (B * D) := by
        rw [eigP_idem hP, eigM_idem hP, eigP_eigM hP, eigM_eigP hP]
        simp only [Matrix.zero_mul, add_zero, wireOp_mul_same]

theorem J_add (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    J y P A B + J y P C D = J y P (A + C) (B + D) := by
  simp only [J, wireOp_add, Matrix.mul_add]
  abel

theorem J_smul (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    c • J y P A B = J y P (c • A) (c • B) := by
  simp only [J, wireOp_smul, Matrix.mul_smul, smul_add]

/-- An operator on the wire alone is the same on both components. -/
theorem wireOp_eq_J (A : Matrix (Fin 2) (Fin 2) ℂ) : wireOp n y A = J y P A A := by
  rw [J, ← Matrix.add_mul, eigP_add_eigM, Matrix.one_mul]

theorem one_eq_J : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = J y P 1 1 := by
  rw [← wireOp_eq_J, wireOp_one]

/-- `P` is `+1` on its first component and `-1` on its second. -/
theorem P_eq_J : P = J y P 1 (-1) := by
  rw [J, show (-1 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 1 by simp, wireOp_smul, wireOp_one,
    Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, neg_one_smul, ← sub_eq_add_neg, eigP_sub_eigM]

end eigen

section more
variable {n : Nat} (y : Fin n) {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem J_mul_wireOp (hP : P * P = 1) (hPy : OffWire n y P) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    J y P A B * wireOp n y C = J y P (A * C) (B * C) := by
  rw [wireOp_eq_J y (P := P) C, J_mul y hP hPy]

theorem wireOp_mul_J (hP : P * P = 1) (hPy : OffWire n y P) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    wireOp n y C * J y P A B = J y P (C * A) (C * B) := by
  rw [wireOp_eq_J y (P := P) C, J_mul y hP hPy]

/-- **`J` on a prepared wire**: when `A` and `B` send the column `C` to multiples of one
column `D`, the wire factors out and the rest acts on `P`'s eigenspaces by the two scalars. -/
theorem J_mul_col (hP : P * P = 1) (hPy : OffWire n y P) {A B C D : Matrix (Fin 2) (Fin 2) ℂ}
    {α β : ℂ} (hA : A * C = α • D) (hB : B * C = β • D) :
    J y P A B * wireOp n y C = (α • eigP P + β • eigM P) * wireOp n y D := by
  rw [J_mul_wireOp y hP hPy, hA, hB, J, wireOp_smul, wireOp_smul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]

theorem J_conjTranspose (hPh : Pᴴ = P) (hPy : OffWire n y P) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (J y P A B)ᴴ = J y P Aᴴ Bᴴ := by
  have hP' : (eigP P)ᴴ = eigP P := by
    simp only [eigP, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hPh]
    congr 1
    simp
  have hM' : (eigM P)ᴴ = eigM P := by
    simp only [eigM, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hPh]
    congr 1
    simp
  simp only [J, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, wireOp_conjTranspose n y, hP',
    hM',
    ← wireOp_eigP y hPy, ← wireOp_eigM y hPy]

/-- A Pauli measurement `P ⊗ U` on `P`'s eigenspaces. -/
theorem mul_wireOp_eq_J (A : Matrix (Fin 2) (Fin 2) ℂ) (hP : P * P = 1) (hPy : OffWire n y P) :
    P * wireOp n y A = J y P A (-A) := by
  calc P * wireOp n y A = J y P 1 (-1) * J y P A A := by rw [← P_eq_J, ← wireOp_eq_J]
    _ = J y P A (-A) := by rw [J_mul y hP hPy]; simp

end more

/-! ## §2. Two commuting involutions -/

section quad
variable {n : Nat} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

theorem vec4_0 (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 0 = a := rfl
theorem vec4_1 (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 1 = b := rfl
theorem vec4_2 (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 2 = c := rfl
theorem vec4_3 (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 3 = d := rfl

/-- `c₀ + c₁ A + c₂ B + c₃ AB`. -/
noncomputable def quad (c : Fin 4 → ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  c 0 • 1 + c 1 • A + c 2 • B + c 3 • (A * B)

variable {A B}

/-- Products multiply in the group algebra of `ℤ₂ × ℤ₂`. -/
theorem quad_mul (hA : A * A = 1) (hB : B * B = 1) (hAB : B * A = A * B) (c d : Fin 4 → ℂ) :
    quad A B c * quad A B d = quad A B ![c 0 * d 0 + c 1 * d 1 + c 2 * d 2 + c 3 * d 3,
      c 0 * d 1 + c 1 * d 0 + c 2 * d 3 + c 3 * d 2,
      c 0 * d 2 + c 2 * d 0 + c 1 * d 3 + c 3 * d 1,
      c 0 * d 3 + c 3 * d 0 + c 1 * d 2 + c 2 * d 1] := by
  have h1 : A * (A * B) = B := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  have h4 : B * (A * B) = A := by rw [← Matrix.mul_assoc, hAB, Matrix.mul_assoc, hB, Matrix.mul_one]
  simp only [quad, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, hA, hB, hAB, h1, h4, vec4_0, vec4_1, vec4_2, vec4_3]
  module

theorem quad_congr {c d : Fin 4 → ℂ} (h : c = d) : quad A B c = quad A B d := by rw [h]

theorem quad_one : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = quad A B ![1, 0, 0, 0] := by
  simp [quad, vec4_2, vec4_3]

theorem quad_A : A = quad A B ![0, 1, 0, 0] := by simp [quad, vec4_2, vec4_3]

theorem quad_B : B = quad A B ![0, 0, 1, 0] := by simp [quad, vec4_2, vec4_3]

theorem quad_AB : A * B = quad A B ![0, 0, 0, 1] := by simp [quad, vec4_2, vec4_3]

end quad

/-! ## §3. A `|Y+⟩` injection on a Pauli-product axis -/

section inject

open FormalRV.PauliRotation (projHalf)

variable {n : Nat} (y : Fin n) {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem wireOp_zero : wireOp n y 0 = 0 := by
  ext i j; simp only [wireOp, Matrix.zero_apply]; split <;> rfl

theorem projHalf_J (A B : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) :
    projHalf (J y P A B) b = J y P (projHalf A b) (projHalf B b) := by
  simp only [projHalf]
  rw [one_eq_J y (P := P), J_smul, J_add, J_smul]

theorem projHalf_wireOp (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) :
    projHalf (wireOp n y A) b = wireOp n y (projHalf A b) := by
  simp only [projHalf, wireOp_smul, wireOp_add, wireOp_one]

/-- The column `|ψ⟩⟨0|`. -/
def col (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, 0; b, 0]

/-- The single-wire Paulis of the source words. -/
theorem pauliZ_eq : (FormalRV.BQCode.Pauli.Z).toMatrix = !![1, 0; 0, -1] := rfl
theorem pauliX_eq : (FormalRV.BQCode.Pauli.X).toMatrix = !![0, 1; 1, 0] := rfl

/-- The `Z` measurement, then the `X` measurement, on the column of `|Y+⟩` (unnormalised):
a multiple of the column of `|±⟩`. -/
theorem zx_col (a b : Bool) :
    projHalf (FormalRV.BQCode.Pauli.X).toMatrix b * (projHalf (FormalRV.BQCode.Pauli.Z).toMatrix a *
      col 1 Complex.I) =
    (if a then Complex.I * (if b then -1 else 1) / 2 else 1 / 2) • col 1 (if b then -1 else 1) := by
  rw [pauliZ_eq, pauliX_eq]
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projHalf, col, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf

theorem projHalf_neg (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) :
    projHalf (-A) b = projHalf A (!b) := by
  cases b
  · simp [projHalf]
  · simp [projHalf]

/-- `J` on the multiples of one column. -/
theorem J_smul_col (C : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) :
    J y P (α • C) (β • C) = (α • eigP P + β • eigM P) * wireOp n y C := by
  rw [J, wireOp_smul, wireOp_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul]

/-- The amplitude of an injection branch. -/
noncomputable def injAmp (a b : Bool) : ℂ :=
  if a then Complex.I * (if b then -1 else 1) / 2 else 1 / 2

/-- The phase an injection leaves on `P`'s `-1` eigenspace: `i`, or `-i` after the
unconditional frame. -/
noncomputable def injPhase (u : Bool) : ℂ := if u then -Complex.I else Complex.I

/-- **One `|Y+⟩` injection on the axis `P`**: prepare `|Y+⟩` on the port `y`, measure `P Z_y`
(outcome `a`) and `X_y` (outcome `b`), apply `P` once per outcome and once more when `u`.  On the
data this is `injAmp a b · (Π₊ + injPhase u · Π₋)`, and the port is left in `|±⟩`. -/
theorem inject_op (hP : P * P = 1) (hPy : OffWire n y P) (a b u : Bool) :
    (if xor a (xor b u) then P else 1) *
      (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) b *
        (projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) a *
          wireOp n y (col 1 Complex.I))) =
    (injAmp a b • (eigP P + injPhase u • eigM P)) * wireOp n y (col 1 (if b then -1 else 1)) := by
  have hF : (if xor a (xor b u) then P else 1) =
      J y P 1 (if xor a (xor b u) then -1 else 1) := by
    split
    · exact P_eq_J y
    · exact one_eq_J y
  rw [hF, mul_wireOp_eq_J y _ hP hPy, projHalf_J y, projHalf_wireOp]
  simp only [J_mul_wireOp y hP hPy, wireOp_mul_J y hP hPy, J_mul y hP hPy, projHalf_neg,
    Matrix.one_mul]
  rw [zx_col, zx_col]
  rw [show ((if xor a (xor b u) then -1 else 1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (if xor a (xor b u) then -1 else 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by split <;> simp]
  simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  rw [J_smul_col, ← Matrix.smul_mul, smul_add, smul_smul]
  congr 3
  cases a <;> cases b <;> cases u <;> simp [injAmp, injPhase] <;> ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

end inject

/-! ## §4. The two `CX` identities -/

section cx

open FormalRV.PauliRotation (projHalf)

variable {n : Nat} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem eigP_quad_A : eigP A = quad A B ![1 / 2, 1 / 2, 0, 0] := by
  simp only [eigP, quad, vec4_0, vec4_1, vec4_2, vec4_3]; module
theorem eigM_quad_A : eigM A = quad A B ![1 / 2, -1 / 2, 0, 0] := by
  simp only [eigM, quad, vec4_0, vec4_1, vec4_2, vec4_3]; module
theorem eigP_quad_B : eigP B = quad A B ![1 / 2, 0, 1 / 2, 0] := by
  simp only [eigP, quad, vec4_0, vec4_1, vec4_2, vec4_3]; module
theorem eigM_quad_B : eigM B = quad A B ![1 / 2, 0, -1 / 2, 0] := by
  simp only [eigM, quad, vec4_0, vec4_1, vec4_2, vec4_3]; module
theorem eigP_quad_AB : eigP (A * B) = quad A B ![1 / 2, 0, 0, 1 / 2] := by
  simp only [eigP, quad, vec4_0, vec4_1, vec4_2, vec4_3]; module
theorem eigM_quad_AB : eigM (A * B) = quad A B ![1 / 2, 0, 0, -1 / 2] := by
  simp only [eigM, quad, vec4_0, vec4_1, vec4_2, vec4_3]; module

/-- `CX` with control `A = Z_c` and target `B = X_t`: `Π₊(A) + Π₋(A) B`. -/
theorem cx_quad : eigP A + eigM A * B = quad A B ![1 / 2, 1 / 2, 1 / 2, -1 / 2] := by
  simp only [eigP, eigM, quad, vec4_0, vec4_1, vec4_2, vec4_3, Matrix.smul_mul, Matrix.sub_mul,
    Matrix.one_mul]
  module

/-- **The three injections are `CX`**: the axes `A B`, then `A`, then `B` (each commuting with
the others), with the phases the pattern's frames leave. -/
theorem injections_cx (hA : A * A = 1) (hB : B * B = 1) (hAB : B * A = A * B) :
    (eigP B + injPhase true • eigM B) *
        ((eigP A + injPhase true • eigM A) * (eigP (A * B) + injPhase false • eigM (A * B))) =
      eigP A + eigM A * B := by
  have e1 : eigP B + injPhase true • eigM B =
      quad A B ![(1 - Complex.I) / 2, 0, (1 + Complex.I) / 2, 0] := by
    rw [eigP_quad_B, eigM_quad_B]
    simp only [quad, injPhase, ite_true, vec4_0, vec4_1, vec4_2, vec4_3]
    module
  have e2 : eigP A + injPhase true • eigM A =
      quad A B ![(1 - Complex.I) / 2, (1 + Complex.I) / 2, 0, 0] := by
    rw [eigP_quad_A, eigM_quad_A]
    simp only [quad, injPhase, ite_true, vec4_0, vec4_1, vec4_2, vec4_3]
    module
  have e3 : eigP (A * B) + injPhase false • eigM (A * B) =
      quad A B ![(1 + Complex.I) / 2, 0, 0, (1 - Complex.I) / 2] := by
    rw [eigP_quad_AB, eigM_quad_AB]
    simp only [quad, injPhase, Bool.false_eq_true, ite_false, vec4_0, vec4_1, vec4_2, vec4_3]
    module
  rw [e1, e2, e3, quad_mul hA hB hAB, quad_mul hA hB hAB, cx_quad]
  apply quad_congr
  funext k
  fin_cases k <;> simp [vec4_2, vec4_3] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end cx

/-! ## §5. The lattice-surgery `CX` -/

section surgery

open FormalRV.PauliRotation (projHalf)

variable {n : Nat} (x : Fin n) {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

/-- The column of `|e⟩`. -/
def ecol (e : Bool) : Matrix (Fin 2) (Fin 2) ℂ := col (if e then 0 else 1) (if e then 1 else 0)

/-- `Z`, `X`, `Z` measurements on the column of `|+⟩` (unnormalised). -/
theorem zxz_col (e s t : Bool) :
    projHalf (FormalRV.BQCode.Pauli.Z).toMatrix e * (projHalf (FormalRV.BQCode.Pauli.X).toMatrix s *
      (projHalf (FormalRV.BQCode.Pauli.Z).toMatrix t * col 1 1)) =
    (if e = t then 1 / 2 else (if s then -1 else 1) / 2 : ℂ) • ecol e := by
  rw [pauliZ_eq, pauliX_eq]
  cases e <;> cases s <;> cases t <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projHalf, col, ecol, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem wireOp_comm_mul {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hM : OffWire n x M)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    wireOp n x U * (M * N) = M * (wireOp n x U * N) := by
  rw [← Matrix.mul_assoc, hM U, Matrix.mul_assoc]

omit x in
theorem offWire_eigP {y : Fin n} (h : OffWire n y A) : OffWire n y (eigP A) :=
  OffWire.smul _ (OffWire.add OffWire.one h)

omit x in
theorem offWire_eigM {y : Fin n} (h : OffWire n y A) : OffWire n y (eigM A) := by
  have e : eigM A = (1 / 2 : ℂ) • (1 + (-1 : ℂ) • A) := by
    rw [eigM, neg_one_smul, sub_eq_add_neg]
  rw [e]
  exact OffWire.smul _ (OffWire.add OffWire.one (OffWire.smul (-1) h))

/-- The data operator of a surgery branch, before its frames. -/
noncomputable def surgG (a b e : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (if e = a then 1 / 2 else (if b then -1 else 1) / 2 : ℂ) • (eigP B * eigP A) +
  (if e = !a then 1 / 2 else (if b then -1 else 1) / 2 : ℂ) • (eigP B * eigM A) +
  (if e = a then 1 / 2 else (if !b then -1 else 1) / 2 : ℂ) • (eigM B * eigP A) +
  (if e = !a then 1 / 2 else (if !b then -1 else 1) / 2 : ℂ) • (eigM B * eigM A)

theorem projHalf_mul_wireOp (hP : A * A = 1) (hPx : OffWire n x A) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (a : Bool) : projHalf (A * wireOp n x U) a =
      eigP A * wireOp n x (projHalf U a) + eigM A * wireOp n x (projHalf U (!a)) := by
  rw [mul_wireOp_eq_J x U hP hPx, projHalf_J x, projHalf_neg, J]

/-- **The surgery block, expanded**: `M(Z_x)`, `M(B X_x)`, `M(A Z_x)` on `|+⟩_x`. -/
theorem surgery_expand (hA : A * A = 1) (hB : B * B = 1) (hAx : OffWire n x A)
    (hBx : OffWire n x B) (a b e : Bool) :
    projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e *
      (projHalf (B * wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix) b *
        (projHalf (A * wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a * wireOp n x (col 1 1))) =
    surgG (A := A) (B := B) a b e * wireOp n x (ecol e) := by
  rw [projHalf_wireOp, projHalf_mul_wireOp x hB hBx, projHalf_mul_wireOp x hA hAx]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    wireOp_comm_mul x (offWire_eigP hAx), wireOp_comm_mul x (offWire_eigM hAx),
    wireOp_comm_mul x (offWire_eigP hBx), wireOp_comm_mul x (offWire_eigM hBx),
    wireOp_mul_same, zxz_col, wireOp_smul, Matrix.mul_smul]
  simp only [surgG, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
  module

theorem quad_add (c d : Fin 4 → ℂ) : quad A B c + quad A B d = quad A B (c + d) := by
  simp only [quad, Pi.add_apply, add_smul]; abel

theorem quad_smul (k : ℂ) (c : Fin 4 → ℂ) : k • quad A B c = quad A B (k • c) := by
  simp only [quad, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

omit x in
theorem A_mul_quad (hA : A * A = 1) (c : Fin 4 → ℂ) :
    A * quad A B c = quad A B ![c 1, c 0, c 3, c 2] := by
  simp only [quad, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hA,
    Matrix.one_mul, vec4_0, vec4_1, vec4_2, vec4_3]
  module

omit x in
theorem B_mul_quad (hB : B * B = 1) (hAB : B * A = A * B) (c : Fin 4 → ℂ) :
    B * quad A B c = quad A B ![c 2, c 3, c 0, c 1] := by
  have h1 : B * (A * B) = A := by rw [← Matrix.mul_assoc, hAB, Matrix.mul_assoc, hB, Matrix.mul_one]
  simp only [quad, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hB, h1, hAB, vec4_0, vec4_1,
    vec4_2, vec4_3]
  module

set_option maxHeartbeats 2000000 in
/-- **The surgery block with its frames is `CX`**: on the branch `a b e`, the frames
`Z_c^b X_t^(a ⊕ e)` turn the block into `± ½ · CX`. -/
theorem surgery_cx (hA : A * A = 1) (hB : B * B = 1) (hAB : B * A = A * B) (a b e : Bool) :
    (if b then A else 1) * ((if xor a e then B else 1) * surgG (A := A) (B := B) a b e) =
      (if xor a e && b then -1 / 2 else 1 / 2 : ℂ) • (eigP A + eigM A * B) := by
  have hG : surgG (A := A) (B := B) a b e = quad A B
      ((if e = a then 1 / 2 else (if b then -1 else 1) / 2 : ℂ) • ![1 / 4, 1 / 4, 1 / 4, 1 / 4] +
       (if e = !a then 1 / 2 else (if b then -1 else 1) / 2 : ℂ) • ![1 / 4, -1 / 4, 1 / 4, -1 / 4] +
       (if e = a then 1 / 2 else (if !b then -1 else 1) / 2 : ℂ) • ![1 / 4, 1 / 4, -1 / 4, -1 / 4] +
       (if e = !a then 1 / 2 else (if !b then -1 else 1) / 2 : ℂ) •
         ![1 / 4, -1 / 4, -1 / 4, 1 / 4]) := by
    simp only [surgG, eigP_quad_A (A := A) (B := B), eigM_quad_A (A := A) (B := B),
      eigP_quad_B (A := A) (B := B), eigM_quad_B (A := A) (B := B), quad_mul hA hB hAB, quad_smul,
      quad_add]
    apply quad_congr
    funext k
    fin_cases k <;> simp [vec4_2, vec4_3] <;> ring
  rw [hG, cx_quad]
  cases a <;> cases b <;> cases e <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, Bool.and_false, Bool.and_true, ite_true, ite_false,
      Matrix.one_mul, A_mul_quad hA, B_mul_quad hB hAB, quad_smul] <;>
    (apply quad_congr; funext k; fin_cases k <;> simp [vec4_2, vec4_3] <;> ring)

end surgery

/-! ## §6. The injection on densities -/

section density

open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile.PreparationExecution (ket)

variable {n : Nat} (y : Fin n) {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem col_eq (a b : ℂ) : col a b = a • ketBra 0 0 + b • ketBra 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [col, ketBra]

theorem reset0_smul (c : ℂ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n y (c • ρ) = c • reset0 n y ρ := by
  simp only [reset0, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- A reset wire is `|0⟩`: projecting it on `|0⟩` changes nothing. -/
theorem reset0_fixed (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    wireOp n y (ketBra 0 0) * reset0 n y ρ * (wireOp n y (ketBra 0 0))ᴴ = reset0 n y ρ := by
  have hk : ∀ c : Fin 2, ketBra 0 0 * ketBra 0 c = ketBra 0 c := fun c ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> fin_cases c <;> simp [ketBra, Matrix.mul_apply]
  simp only [reset0, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, wireOp_mul_same, hk, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, wireOp_mul_same, hk]

/-- Resetting a wire that holds the column `(a, b)` over a reset state weighs it by
`|a|² + |b|²`. -/
theorem reset0_col (a b : ℂ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n y (wireOp n y (col a b) * reset0 n y ρ * (wireOp n y (col a b))ᴴ) =
      (a * star a + b * star b) • reset0 n y ρ := by
  have hk : ∀ c : Fin 2, ketBra 0 c * col a b = (if c = 0 then a else b) • ketBra 0 0 := fun c ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> fin_cases c <;> simp [ketBra, col, Matrix.mul_apply]
  set σ := reset0 n y ρ with hσ
  have hterm : ∀ c : Fin 2, wireOp n y (ketBra 0 c) *
      (wireOp n y (col a b) * σ * (wireOp n y (col a b))ᴴ) * (wireOp n y (ketBra 0 c))ᴴ =
      ((if c = 0 then a else b) * star (if c = 0 then a else b)) • σ := by
    intro c
    have e : wireOp n y (ketBra 0 c) * wireOp n y (col a b) =
        (if c = 0 then a else b) • wireOp n y (ketBra 0 0) := by
      rw [wireOp_mul_same, hk, wireOp_smul]
    calc _ = (wireOp n y (ketBra 0 c) * wireOp n y (col a b)) * σ *
          (wireOp n y (ketBra 0 c) * wireOp n y (col a b))ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, hσ, reset0_fixed]
  rw [reset0, Fin.sum_univ_two, hterm, hterm, ← add_smul]
  simp

theorem insertOp_one (W : Fin 1 → Fin n) (ψ : Bits 1 → ℂ) :
    insertOp n W ψ = wireOp n (W 0) (col (ψ fun _ ↦ 0) (ψ fun _ ↦ 1)) := by
  rw [col_eq, wireOp_add, wireOp_smul, wireOp_smul, insertOp,
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
      (fun c ↦ ψ (fun _ ↦ c) • wireOp n (W 0) (ketBra c 0))]
  · simp [Fin.sum_univ_two]
  · intro p
    have hp : p = fun _ ↦ p 0 := funext fun t ↦ by rw [Subsingleton.elim t 0]
    conv_lhs => rw [hp]
    simp [List.ofFn_succ]

theorem resets_one (W : Fin 1 → Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    resets n (List.ofFn W) ρ = reset0 n (W 0) ρ := by
  simp [resets, List.ofFn_succ]

theorem bits_symm_one (c : Fin 2) : (bits.symm (fun _ : Fin 1 ↦ c) : Fin (2 ^ 1)) = c := by
  apply Fin.ext
  rw [bits_symm_val]
  simp

theorem ket_yState (c : Fin 2) :
    ket .yState ((bits (n := 1)).symm fun _ ↦ c) =
      if c = 0 then ((Real.sqrt 2 : ℂ))⁻¹ else Complex.I * ((Real.sqrt 2 : ℂ))⁻¹ := by
  show FormalRV.QParamPPM.QuarterRotChannel.yKet (bits.symm fun _ : Fin 1 ↦ c) 0 = _
  rw [bits_symm_one]
  fin_cases c <;> simp [FormalRV.QParamPPM.QuarterRotChannel.yKet, div_eq_mul_inv]

/-- The prepared column of `|Y+⟩`. -/
theorem ket_yState_col :
    col (ket .yState ((bits (n := 1)).symm fun _ ↦ 0))
        (ket .yState ((bits (n := 1)).symm fun _ ↦ 1)) =
      ((Real.sqrt 2 : ℂ)⁻¹) • col 1 Complex.I := by
  rw [ket_yState, ket_yState]
  ext i j; fin_cases i <;> fin_cases j <;> simp [col, mul_comm]

theorem offWire_Q (hPy : OffWire n y P) (γ : ℂ) : OffWire n y (eigP P + γ • eigM P) :=
  OffWire.add (offWire_eigP hPy) (OffWire.smul _ (offWire_eigM hPy))

theorem injAmp_norm (a b : Bool) : injAmp a b * star (injAmp a b) = 1 / 4 := by
  cases a <;> cases b <;> simp [injAmp] <;> ring_nf <;> simp [Complex.ext_iff] <;> norm_num

/-- **The injection on densities**: preparing `|Y+⟩` on the port `y`, the two measurements and
the frames, then resetting the dead port, is `¼ · Q (reset ρ) Q†` with
`Q = Π₊ + injPhase u · Π₋`, on every branch. -/
theorem inject_density (hP : P * P = 1) (hPy : OffWire n y P) (W : Fin 1 → Fin n) (hW : W 0 = y)
    (a b u : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n y (((if xor a (xor b u) then P else 1) *
        (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) b *
          projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) a)) *
        prepW n W (fun p ↦ ket .yState (bits.symm p)) ρ *
      ((if xor a (xor b u) then P else 1) *
        (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) b *
          projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) a))ᴴ) =
    (1 / 4 : ℂ) • ((eigP P + injPhase u • eigM P) * reset0 n y ρ *
      (eigP P + injPhase u • eigM P)ᴴ) := by
  set K := (if xor a (xor b u) then P else 1) *
    (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) b *
      projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) a)
  set Q := eigP P + injPhase u • eigM P
  have hKC : K * wireOp n y (col 1 Complex.I) =
      injAmp a b • (Q * wireOp n y (col 1 (if b then -1 else 1))) := by
    rw [← Matrix.smul_mul, ← inject_op y hP hPy a b u]
    simp only [K, Matrix.mul_assoc]
  have hprep : prepW n W (fun p ↦ ket .yState (bits.symm p)) ρ =
      ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) •
        (wireOp n y (col 1 Complex.I) * reset0 n y ρ * (wireOp n y (col 1 Complex.I))ᴴ) := by
    rw [prepW, insertOp_one, resets_one, hW]
    erw [ket_yState_col]
    rw [wireOp_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
  have hQ := offWire_Q y hPy (injAmp a b * 0 + injPhase u)
  simp only [mul_zero, zero_add] at hQ
  set σ := reset0 n y ρ
  set CX := col 1 (if b then -1 else 1 : ℂ)
  have hKW : K * prepW n W (fun p ↦ ket .yState (bits.symm p)) ρ * Kᴴ =
      ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) •
        ((K * wireOp n y (col 1 Complex.I)) * σ * (K * wireOp n y (col 1 Complex.I))ᴴ) := by
    rw [hprep]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc reset0 n y (K * prepW n W (fun p ↦ ket .yState (bits.symm p)) ρ * Kᴴ)
      = reset0 n y ((((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) *
          (injAmp a b * star (injAmp a b))) •
          (Q * (wireOp n y CX * σ * (wireOp n y CX)ᴴ) * Qᴴ)) := by
        rw [hKW, hKC]
        refine congrArg (reset0 n y) ?_
        simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.conjTranspose_mul, Matrix.mul_assoc]
        refine congrArg₂ _ ?_ rfl
        ring
    _ = (1 / 4 : ℂ) • (Q * σ * Qᴴ) := by
        rw [reset0_smul, reset0_conj hQ (OffWire.conjTranspose hQ), reset0_col, injAmp_norm]
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        refine congrArg₂ _ ?_ rfl
        have h2 : ((Real.sqrt 2 : ℂ)⁻¹ * star ((Real.sqrt 2 : ℂ)⁻¹)) = 1 / 2 := by
          rw [show star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ by simp]
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        rw [h2]
        split <;> simp <;> ring

end density

/-! ## §7. Three injections, their ports reset -/

section three

open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile.PreparationExecution (ket)

variable {n : Nat}

/-- The operator of one injection branch: `inject_density`'s `K`. -/
noncomputable def injK (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (y : Fin n) (x z u : Bool) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (if xor x (xor z u) then P else 1) *
    (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) z *
      projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) x)

/-- One injection branch on a density: prepare the port `W`, then `injK`. -/
noncomputable def injStep (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (y : Fin n)
    (W : Fin 1 → Fin n) (x z u : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  injK P y x z u * prepW n W (fun p ↦ ket .yState (bits.symm p)) ρ * (injK P y x z u)ᴴ

theorem offWire_projHalf' {w : Fin n} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : OffWire n w M) (b : Bool) : OffWire n w (projHalf M b) :=
  OffWire.smul _ (OffWire.add OffWire.one (OffWire.smul _ h))

theorem offWire_injK {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {y w : Fin n} (hyw : y ≠ w)
    (hP : OffWire n w P) (x z u : Bool) : OffWire n w (injK P y x z u) := by
  unfold injK
  refine OffWire.mul ?_ (OffWire.mul (offWire_projHalf' (offWire_wireOp hyw _) _)
    (offWire_projHalf' (OffWire.mul hP (offWire_wireOp hyw _)) _))
  split
  · exact hP
  · exact OffWire.one


/-- Conjugation by `P` when `b`: a conditional Pauli frame. -/
noncomputable def frameIf (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (b : Bool)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if b then P * ρ * Pᴴ else ρ

theorem projHalf_conjTranspose {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : Mᴴ = M)
    (b : Bool) : (projHalf M b)ᴴ = projHalf M b := by
  cases b <;> simp [projHalf, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, h]

/-- **The frames of one injection are one operator**: the two measurements, then the axis once
per outcome and once more when `u`, conjugate by `injK`. -/
theorem frames_injK {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {y : Fin n} (hP : P * P = 1)
    (hPh : Pᴴ = P) (hPy : OffWire n y P) (x z u : Bool) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    frameIf P u (frameIf P z (frameIf P x
      (projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) z *
        (projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) x * X *
          projHalf (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix) x) *
        projHalf (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix) z))) =
      injK P y x z u * X * (injK P y x z u)ᴴ := by
  have hZ : (wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ =
      wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [wireOp_conjTranspose]; congr 1; rw [pauliZ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hX : (wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix)ᴴ =
      wireOp n y (FormalRV.BQCode.Pauli.X).toMatrix := by
    rw [wireOp_conjTranspose]; congr 1; rw [pauliX_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hPZ : (P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ =
      P * wireOp n y (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [Matrix.conjTranspose_mul, hZ, hPh, hPy]
  have hPP : ∀ Y : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, P * (P * Y) = Y := fun Y ↦ by
    rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  cases x <;> cases z <;> cases u <;>
    simp [frameIf, injK, Matrix.conjTranspose_mul, projHalf_conjTranspose hPZ,
      projHalf_conjTranspose hX, hPh, Matrix.mul_assoc, hPP, hP]

/-- The phase operator an injection leaves on the data. -/
noncomputable abbrev injQ (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (u : Bool) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  eigP P + injPhase u • eigM P

theorem inject_density' {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (y : Fin n) (hP : P * P = 1)
    (hPy : OffWire n y P) (W : Fin 1 → Fin n) (hW : W 0 = y) (x z u : Bool)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n y (injStep P y W x z u ρ) = (1 / 4 : ℂ) • (injQ P u * reset0 n y ρ * (injQ P u)ᴴ) :=
  inject_density y hP hPy W hW x z u ρ

/-- The ports' resets pass through an injection on another port. -/
theorem reset0_injStep {P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {y w : Fin n} (hyw : y ≠ w)
    (hPw : OffWire n w P) {W : Fin 1 → Fin n} (hW : W 0 = y) (x z u : Bool)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n w (injStep P y W x z u ρ) = injStep P y W x z u (reset0 n w ρ) := by
  unfold injStep
  rw [reset0_conj (offWire_injK hyw hPw x z u) (OffWire.conjTranspose (offWire_injK hyw hPw x z u)),
    prepW_reset0_nmem (fun t ↦ by rw [Subsingleton.elim t 0, hW]; exact hyw)]

/-- **ppmc's CX, on densities**: the three injections on `A B`, `A` and `B` (on ports
`y₀ y₁ y₂`), with their ports reset, are `1/64 · CX ρ' CX†` on every branch, `ρ'` the input with
the ports reset. -/
theorem three_injections {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : B * A = A * B) {y₀ y₁ y₂ : Fin n}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂)
    (hA0 : OffWire n y₀ A) (hA1 : OffWire n y₁ A) (hA2 : OffWire n y₂ A)
    (hB0 : OffWire n y₀ B) (hB1 : OffWire n y₁ B) (hB2 : OffWire n y₂ B)
    {W₀ W₁ W₂ : Fin 1 → Fin n} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁) (hW₂ : W₂ 0 = y₂)
    (x₀ z₀ x₁ z₁ x₂ z₂ : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n y₀ (reset0 n y₁ (reset0 n y₂
      (injStep B y₂ W₂ x₂ z₂ true (injStep A y₁ W₁ x₁ z₁ true
        (injStep (A * B) y₀ W₀ x₀ z₀ false ρ))))) =
      (1 / 64 : ℂ) • ((eigP A + eigM A * B) * reset0 n y₀ (reset0 n y₁ (reset0 n y₂ ρ)) *
        (eigP A + eigM A * B)ᴴ) := by
  have hABAB : A * B * (A * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hAB, Matrix.mul_assoc, hB, Matrix.mul_one, hA]
  have hQ := fun (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (w : Fin n) (h : OffWire n w P)
      (u : Bool) ↦ offWire_Q w h (injPhase u)
  -- the last injection
  rw [inject_density' y₂ hB hB2 W₂ hW₂, reset0_smul, reset0_smul,
    reset0_conj (hQ B y₁ hB1 true) (OffWire.conjTranspose (hQ B y₁ hB1 true)),
    reset0_conj (hQ B y₀ hB0 true) (OffWire.conjTranspose (hQ B y₀ hB0 true))]
  -- the middle one
  rw [reset0_injStep h12 hA2 hW₁, reset0_comm y₁ y₂, ← reset0_comm y₁ y₂,
    inject_density' y₁ hA hA1 W₁ hW₁, reset0_smul,
    reset0_conj (hQ A y₀ hA0 true) (OffWire.conjTranspose (hQ A y₀ hA0 true))]
  -- the first one
  rw [reset0_injStep h02 (OffWire.mul hA2 hB2) hW₀, reset0_injStep h01 (OffWire.mul hA1 hB1) hW₀,
    inject_density' y₀ hABAB (OffWire.mul hA0 hB0) W₀ hW₀, ← injections_cx hA hB hAB]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]
  congr 1
  norm_num

/-- The `CZ` pattern's order of the same three injections gives the same operator. -/
theorem injections_cz {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : A * A = 1) (hB : B * B = 1)
    (hAB : B * A = A * B) :
    (eigP (A * B) + injPhase false • eigM (A * B)) *
        ((eigP B + injPhase true • eigM B) * (eigP A + injPhase true • eigM A)) =
      eigP A + eigM A * B := by
  have e1 : eigP B + injPhase true • eigM B =
      quad A B ![(1 - Complex.I) / 2, 0, (1 + Complex.I) / 2, 0] := by
    rw [eigP_quad_B, eigM_quad_B]
    simp only [quad, injPhase, ite_true, vec4_0, vec4_1, vec4_2, vec4_3]
    module
  have e2 : eigP A + injPhase true • eigM A =
      quad A B ![(1 - Complex.I) / 2, (1 + Complex.I) / 2, 0, 0] := by
    rw [eigP_quad_A, eigM_quad_A]
    simp only [quad, injPhase, ite_true, vec4_0, vec4_1, vec4_2, vec4_3]
    module
  have e3 : eigP (A * B) + injPhase false • eigM (A * B) =
      quad A B ![(1 + Complex.I) / 2, 0, 0, (1 - Complex.I) / 2] := by
    rw [eigP_quad_AB, eigM_quad_AB]
    simp only [quad, injPhase, Bool.false_eq_true, ite_false, vec4_0, vec4_1, vec4_2, vec4_3]
    module
  rw [e1, e2, e3, quad_mul hA hB hAB, quad_mul hA hB hAB, cx_quad]
  apply quad_congr
  funext k
  fin_cases k <;> simp [vec4_2, vec4_3] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **ppmc's CZ, on densities**: the three injections on `A`, `B` and `A B` (on ports
`y₀ y₁ y₂`), with their ports reset, are `1/64 · CZ ρ' CZ†` on every branch, `CZ` being
`Π₊(A) + Π₋(A) B` with `B = Z_t`. -/
theorem three_injections_cz {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : B * A = A * B) {y₀ y₁ y₂ : Fin n}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂)
    (hA0 : OffWire n y₀ A) (hA1 : OffWire n y₁ A) (hA2 : OffWire n y₂ A)
    (hB0 : OffWire n y₀ B) (hB1 : OffWire n y₁ B) (hB2 : OffWire n y₂ B)
    {W₀ W₁ W₂ : Fin 1 → Fin n} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁) (hW₂ : W₂ 0 = y₂)
    (x₀ z₀ x₁ z₁ x₂ z₂ : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n y₀ (reset0 n y₁ (reset0 n y₂
      (injStep (A * B) y₂ W₂ x₂ z₂ false (injStep B y₁ W₁ x₁ z₁ true
        (injStep A y₀ W₀ x₀ z₀ true ρ))))) =
      (1 / 64 : ℂ) • ((eigP A + eigM A * B) * reset0 n y₀ (reset0 n y₁ (reset0 n y₂ ρ)) *
        (eigP A + eigM A * B)ᴴ) := by
  have hABAB : A * B * (A * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hAB, Matrix.mul_assoc, hB, Matrix.mul_one, hA]
  have hQ := fun (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (w : Fin n) (h : OffWire n w P)
      (u : Bool) ↦ offWire_Q w h (injPhase u)
  rw [inject_density' y₂ hABAB (OffWire.mul hA2 hB2) W₂ hW₂, reset0_smul, reset0_smul,
    reset0_conj (hQ (A * B) y₁ (OffWire.mul hA1 hB1) false)
      (OffWire.conjTranspose (hQ (A * B) y₁ (OffWire.mul hA1 hB1) false)),
    reset0_conj (hQ (A * B) y₀ (OffWire.mul hA0 hB0) false)
      (OffWire.conjTranspose (hQ (A * B) y₀ (OffWire.mul hA0 hB0) false))]
  rw [reset0_injStep h12 hB2 hW₁, inject_density' y₁ hB hB1 W₁ hW₁, reset0_smul,
    reset0_conj (hQ B y₀ hB0 true) (OffWire.conjTranspose (hQ B y₀ hB0 true))]
  rw [reset0_injStep h02 hA2 hW₀, reset0_injStep h01 hA1 hW₀,
    inject_density' y₀ hA hA0 W₀ hW₀, ← injections_cz hA hB hAB]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]
  congr 1
  norm_num

end three

/-! ## §8. Resets depend on the set of wires -/

section resets

variable {n : Nat}

theorem resets_append (l l' : List (Fin n)) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    resets n (l ++ l') ρ = resets n l (resets n l' ρ) := by
  simp [resets, List.foldr_append]

theorem resets_cons_mem {w : Fin n} :
    ∀ {l : List (Fin n)}, w ∈ l → ∀ ρ, resets n (w :: l) ρ = resets n l ρ
  | v :: l, h, ρ => by
      simp only [resets, List.foldr_cons]
      by_cases hv : v = w
      · subst hv; exact reset0_idem v _
      · have hl : w ∈ l := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hv
          · exact h
        have ih := resets_cons_mem hl ρ
        simp only [resets, List.foldr_cons] at ih
        rw [reset0_comm, ih]

theorem resets_perm {l l' : List (Fin n)} (h : l.Perm l') :
    ∀ ρ, resets n l ρ = resets n l' ρ := by
  induction h with
  | nil => intro ρ; rfl
  | cons w _ ih => intro ρ; exact congrArg (reset0 n w) (ih ρ)
  | swap v w l => intro ρ; exact reset0_comm w v _
  | trans _ _ ih₁ ih₂ => intro ρ; rw [ih₁, ih₂]

theorem resets_dedup : ∀ (l : List (Fin n)) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
    resets n l ρ = resets n l.dedup ρ
  | [], _ => rfl
  | w :: l, ρ => by
      by_cases hw : w ∈ l
      · rw [resets_cons_mem hw, List.dedup_cons_of_mem hw, resets_dedup l]
      · rw [List.dedup_cons_of_notMem hw]
        exact congrArg (reset0 n w) (resets_dedup l ρ)

/-- **Resets depend only on the set of wires reset.** -/
theorem resets_congr {l l' : List (Fin n)} (h : ∀ w, w ∈ l ↔ w ∈ l')
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : resets n l ρ = resets n l' ρ := by
  rw [resets_dedup l, resets_dedup l']
  refine resets_perm ((List.perm_ext_iff_of_nodup (List.nodup_dedup l) (List.nodup_dedup l')).mpr
    fun w ↦ ?_) ρ
  simp only [List.mem_dedup, h]

theorem _root_.FormalRV.Compile.Passes.WireView.Wiring.live_killSrcs {m m2 : Nat}
    (ω : Wiring m m2) (ws : List (Fin m)) (w : Fin m) :
    (ω.killSrcs ws).Live w ↔ ω.Live w ∧ w ∉ ws := by
  simp only [Wiring.Live, ω.killSrcs_src]
  constructor
  · rintro ⟨e, he⟩
    cases h : ω.src e with
    | none => simp [h] at he
    | some v =>
        simp only [h] at he
        split at he
        · cases he
        · cases he; exact ⟨⟨e, h⟩, by assumption⟩
  · rintro ⟨⟨e, he⟩, hw⟩
    exact ⟨e, by simp [he, hw]⟩

/-- **Killing carriers is resetting their wires.** -/
theorem _root_.FormalRV.Compile.Passes.WireView.Wiring.clean_killSrcs {m m2 : Nat}
    (ω : Wiring m m2) (ws : List (Fin m))
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (ω.killSrcs ws).clean ρ = ω.clean (resets m ws ρ) := by
  simp only [Wiring.clean]
  rw [← resets_append]
  apply resets_congr
  intro w
  simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_append,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, ω.live_killSrcs]
  tauto

end resets

/-! ## §9. Pauli wires and cleaned states -/

section wires

variable {n : Nat}

theorem wireOp_pauliZ_sq (w : Fin n) :
    wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix * wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix =
      1 := by
  rw [wireOp_mul_same, pauliZ_eq,
    show (!![1, 0; 0, -1] * !![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
    = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp, wireOp_one]

theorem wireOp_pauliX_sq (w : Fin n) :
    wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix * wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix =
      1 := by
  rw [wireOp_mul_same, pauliX_eq, show (!![0, 1; 1, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp, wireOp_one]

theorem wireOp_pauliZ_herm (w : Fin n) :
    (wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ =
      wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix := by
  rw [wireOp_conjTranspose]; congr 1; rw [pauliZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem wireOp_pauliX_herm (w : Fin n) :
    (wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix)ᴴ =
      wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix := by
  rw [wireOp_conjTranspose]; congr 1; rw [pauliX_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem resets_smul (c : ℂ) :
    ∀ (l : List (Fin n)) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      resets n l (c • ρ) = c • resets n l ρ
  | [], _ => rfl
  | w :: l, ρ => by
      show reset0 n w (resets n l (c • ρ)) = c • reset0 n w (resets n l ρ)
      rw [resets_smul c l ρ, reset0_smul]

theorem _root_.FormalRV.Compile.Passes.WireView.Wiring.clean_smul {m m2 : Nat}
    (ω : Wiring m m2) (c : ℂ)
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : ω.clean (c • ρ) = c • ω.clean ρ :=
  resets_smul c _ ρ

/-- **Resetting ports of a cleaned state**: after killing their carriers, the cleaned state is
the view without them. -/
theorem _root_.FormalRV.Compile.Passes.WireView.Wiring.clean_resets_view {m m2 : Nat}
    (ω : Wiring m m2) (ws : List (Fin m))
    {ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} {R : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ}
    (h : ω.clean ρ = ω.view R) : ω.clean (resets m ws ρ) = (ω.killSrcs ws).view R := by
  rw [← ω.resets_view ws R, ← h, Wiring.clean, Wiring.clean, ← resets_append, ← resets_append]
  apply resets_congr
  intro w
  simp only [List.mem_append]
  tauto

end wires

/-! ## §10. The lattice-surgery gate on densities -/

section surgeryDensity

open FormalRV.PauliRotation (projHalf)

variable {n : Nat} (x : Fin n) {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

theorem surgAmp_norm (a b e : Bool) :
    (if xor a e && b then -1 / 2 else 1 / 2 : ℂ) * star (if xor a e && b then -1 / 2 else 1 / 2 : ℂ)
      = 1 / 4 := by
  split <;> simp <;> norm_num

/-- **The lattice-surgery gate on densities**: `|+⟩` on the ancilla `x`, the three
measurements (outcomes `a b e`) and the frames `A^b B^(a ⊕ e)`, are `1/8 · CX (|e⟩⟨e|_x ⊗
reset ρ) CX†` on every branch. -/
theorem surgery_density (hA : A * A = 1) (hB : B * B = 1) (hAB : B * A = A * B)
    (hAx : OffWire n x A) (hBx : OffWire n x B) (W : Fin 1 → Fin n) (hW : W 0 = x)
    (a b e : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((if b then A else 1) * ((if xor a e then B else 1) *
        (projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e *
          (projHalf (B * wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix) b *
            projHalf (A * wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a)))) *
        prepW n W plusKet ρ *
      ((if b then A else 1) * ((if xor a e then B else 1) *
        (projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e *
          (projHalf (B * wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix) b *
            projHalf (A * wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a))))ᴴ =
    (1 / 8 : ℂ) • ((eigP A + eigM A * B) *
      (wireOp n x (ecol e) * reset0 n x ρ * (wireOp n x (ecol e))ᴴ) *
      (eigP A + eigM A * B)ᴴ) := by
  set K := (if b then A else 1) * ((if xor a e then B else 1) *
    (projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e *
      (projHalf (B * wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix) b *
        projHalf (A * wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a)))
  set κ : ℂ := if xor a e && b then -1 / 2 else 1 / 2
  have hKC : K * wireOp n x (col 1 1) = κ • ((eigP A + eigM A * B) * wireOp n x (ecol e)) := by
    have hexp := surgery_expand x hA hB hAx hBx a b e
    calc K * wireOp n x (col 1 1)
        = (if b then A else 1) * ((if xor a e then B else 1) *
            (projHalf (wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) e *
              (projHalf (B * wireOp n x (FormalRV.BQCode.Pauli.X).toMatrix) b *
                (projHalf (A * wireOp n x (FormalRV.BQCode.Pauli.Z).toMatrix) a *
                  wireOp n x (col 1 1))))) := by simp only [K, Matrix.mul_assoc]
      _ = (if b then A else 1) * ((if xor a e then B else 1) *
            (surgG (A := A) (B := B) a b e * wireOp n x (ecol e))) := by rw [hexp]
      _ = ((if b then A else 1) * ((if xor a e then B else 1) * surgG (A := A) (B := B) a b e)) *
            wireOp n x (ecol e) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [surgery_cx hA hB hAB a b e, Matrix.smul_mul]
  have hprep : prepW n W plusKet ρ =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
        (wireOp n x (col 1 1) * reset0 n x ρ * (wireOp n x (col 1 1))ᴴ) := by
    rw [prepW, insertOp_one, resets_one, hW,
      show col (plusKet fun _ ↦ 0) (plusKet fun _ ↦ 1) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • col 1 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [col, plusKet],
      wireOp_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
  have hKW : K * prepW n W plusKet ρ * Kᴴ =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) •
        ((K * wireOp n x (col 1 1)) * reset0 n x ρ * (K * wireOp n x (col 1 1))ᴴ) := by
    rw [hprep]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hKW, hKC]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]
  congr 1
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) = 1 / 2 := by
    rw [show star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ by simp]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h2, mul_comm (star κ), surgAmp_norm]
  norm_num

end surgeryDensity

/-! ## §11. A dead extended wire -/

section deadWire

variable {m m2 : Nat}

/-- The dead-wire assignments, by their value on a dead wire `e`. -/
theorem sum_dead_free (ω : Wiring m m2) {e : Fin m2} (he : ω.src e = none)
    (g : Bits m2 → ℂ) :
    ∑ a ∈ Finset.univ.filter ω.DeadOK, g a =
      ∑ c : Fin 2, ∑ a ∈ Finset.univ.filter (fun a ↦ ω.DeadOK a ∧ a e = 0),
        g (Function.update a e c) := by
  rw [← Finset.sum_product' (s := Finset.univ)
    (t := Finset.univ.filter (fun a ↦ ω.DeadOK a ∧ a e = 0))
    (f := fun c a ↦ g (Function.update a e c))]
  symm
  refine Finset.sum_bij' (fun p _ ↦ Function.update p.2 e p.1)
    (fun a _ ↦ (a e, Function.update a e 0)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, a⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro f hf
    by_cases hfe : f = e
    · subst hfe; simp [he] at hf
    · rw [Function.update_of_ne hfe]; exact hp.1 f hf
  · intro a ha
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨fun f hf ↦ ?_, by simp⟩
    by_cases hfe : f = e
    · subst hfe; simp [he] at hf
    · rw [Function.update_of_ne hfe]; exact ha f hf
  · rintro ⟨c, a⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, true_and]
    funext f
    by_cases hfe : f = e
    · subst hfe; simp [hp.2]
    · simp [Function.update_of_ne hfe]
  · intro a _
    simp
  · intro p _
    rfl

theorem _root_.FormalRV.Compile.Passes.WireView.Wiring.lift_update_dead
    (ω : Wiring m m2) {e : Fin m2} (he : ω.src e = none) (x : Bits m)
    (a : Bits m2) (c : Fin 2) :
    Function.update (ω.lift x a) e c = ω.lift x (Function.update a e c) := by
  funext f
  by_cases hfe : f = e
  · subst hfe; simp [Wiring.lift, he]
  · simp only [Function.update_of_ne hfe, Wiring.lift]

/-- The entries of a column held on wire `e` over a reset state. -/
theorem col_reset_apply (e : Fin m2) (a b : ℂ) (Y : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ)
    (x y : Bits m2) :
    (wireOp m2 e (col a b) * reset0 m2 e Y * (wireOp m2 e (col a b))ᴴ) (bits.symm x) (bits.symm y) =
      (if x e = 0 then a else b) * star (if y e = 0 then a else b) *
        ∑ c : Fin 2, Y (bits.symm (Function.update x e c)) (bits.symm (Function.update y e c)) := by
  rw [wireOp_conjTranspose, Matrix.mul_apply, sum_wireOp_right e _ y]
  simp only [Matrix.mul_apply]
  simp only [sum_wireOp_left e _ x]
  simp only [Fin.sum_univ_two, reset0_apply, Function.update_self, Function.update_idem]
  rcases Fin.exists_fin_two.mp ⟨x e, rfl⟩ with hx | hx <;>
    rcases Fin.exists_fin_two.mp ⟨y e, rfl⟩ with hy | hy <;>
    simp [col, hx, hy, Matrix.conjTranspose_apply] <;> ring

/-- **A dead extended wire holding the column `(a, b)` over a reset state weighs the view by
`|a|² + |b|²`.** -/
theorem _root_.FormalRV.Compile.Passes.WireView.Wiring.view_dead_col
    (ω : Wiring m m2) {e : Fin m2} (he : ω.src e = none) (a b : ℂ)
    (Y : Matrix (Fin (2 ^ m2)) (Fin (2 ^ m2)) ℂ) :
    ω.view (wireOp m2 e (col a b) * reset0 m2 e Y * (wireOp m2 e (col a b))ᴴ) =
      (a * star a + b * star b) • ω.view Y := by
  ext i j
  simp only [Wiring.view, Matrix.smul_apply, smul_eq_mul]
  split
  · rw [sum_dead_free ω he, sum_dead_free ω he]
    simp only [col_reset_apply, Function.update_self, ← ω.lift_update_dead he,
      Function.update_idem]
    simp only [Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    ring
  · simp

end deadWire

/-! ## §12. ppmc's `H`, and `H CX H`

The fusion `fuse-hcxh` (R1's `match_hcxh`) replaces `H_t CX(c,t) H_t` by the lattice-surgery
`CZ`.  ppmc writes `H` as three same-sign quarters `R(Z) R(X) R(Z)`, and `injections_h` says
they are `H` up to a phase; `h_cx_h` conjugates the `CX` into the `CZ`.  `three_injections_gen`
is `three_injections` for any three axes. -/

section hadamard

open FormalRV.PauliRotation (projHalf)

variable {n : Nat}

/-- `√2 H`, unnormalised. -/
def hMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

theorem eigP_wireOp (w : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    eigP (wireOp n w U) = wireOp n w ((1 / 2 : ℂ) • (1 + U)) := by
  rw [eigP, wireOp_smul, wireOp_add, wireOp_one]

theorem eigM_wireOp (w : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    eigM (wireOp n w U) = wireOp n w ((1 / 2 : ℂ) • (1 - U)) := by
  rw [eigM, wireOp_smul, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ U, wireOp_add,
    wireOp_one, wireOp_smul, neg_one_smul]

theorem injQ_wireOp (w : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) (u : Bool) :
    injQ (wireOp n w U) u = wireOp n w ((1 / 2 : ℂ) • (1 + U) + injPhase u • ((1 / 2 : ℂ) • (1 - U))) := by
  rw [injQ, eigP_wireOp, eigM_wireOp, ← wireOp_smul, ← wireOp_add]

/-- **ppmc's `H`**: the same-sign quarters on `Z`, `X`, `Z` of one wire are `(1 + i)/2 · √2 H`. -/
theorem injections_h (w : Fin n) :
    injQ (wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix) false *
        (injQ (wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix) false *
          injQ (wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix) false) =
      ((1 + Complex.I) / 2) • wireOp n w hMat := by
  rw [injQ_wireOp, injQ_wireOp, wireOp_mul_same, wireOp_mul_same, ← wireOp_smul]
  congr 1
  rw [pauliZ_eq, pauliX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMat, injPhase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem hMat_sq : hMat * hMat = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem hMat_X_hMat :
    hMat * ((FormalRV.BQCode.Pauli.X).toMatrix * hMat) =
      (2 : ℂ) • (FormalRV.BQCode.Pauli.Z).toMatrix := by
  rw [pauliZ_eq, pauliX_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- **`H CX H` is `CZ`**: conjugating `Π₊(A) + Π₋(A) X_w` by `√2 H` on the target wire gives
`2 (Π₊(A) + Π₋(A) Z_w)`, for `A` off that wire. -/
theorem h_cx_h {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {w : Fin n} (hA : OffWire n w A) :
    wireOp n w hMat * ((eigP A + eigM A * wireOp n w (FormalRV.BQCode.Pauli.X).toMatrix) *
        wireOp n w hMat) =
      (2 : ℂ) • (eigP A + eigM A * wireOp n w (FormalRV.BQCode.Pauli.Z).toMatrix) := by
  have hP := offWire_eigP (y := w) hA
  have hM := offWire_eigM (y := w) hA
  rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc (wireOp n w hMat) (eigP A), hP hMat,
    Matrix.mul_assoc, wireOp_mul_same, hMat_sq, wireOp_smul, wireOp_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (wireOp n w hMat) (eigM A), hM hMat,
    Matrix.mul_assoc, wireOp_mul_same, wireOp_mul_same, hMat_X_hMat,
    wireOp_smul, Matrix.mul_smul, smul_add]

/-- **Three injections, their ports reset**, on any three involutions off the ports: every branch
is `1/64 · U ρ' U†`, `U` the product of their phase operators and `ρ'` the input with the ports
reset. -/
theorem three_injections_gen {P₁ P₂ P₃ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h₁ : P₁ * P₁ = 1) (h₂ : P₂ * P₂ = 1) (h₃ : P₃ * P₃ = 1) {y₀ y₁ y₂ : Fin n}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂)
    (h₁0 : OffWire n y₀ P₁) (h₁1 : OffWire n y₁ P₁) (h₁2 : OffWire n y₂ P₁)
    (h₂0 : OffWire n y₀ P₂) (h₂1 : OffWire n y₁ P₂) (h₂2 : OffWire n y₂ P₂)
    (h₃0 : OffWire n y₀ P₃) (h₃1 : OffWire n y₁ P₃) (h₃2 : OffWire n y₂ P₃)
    {W₀ W₁ W₂ : Fin 1 → Fin n} (hW₀ : W₀ 0 = y₀) (hW₁ : W₁ 0 = y₁) (hW₂ : W₂ 0 = y₂)
    (u₁ u₂ u₃ x₀ z₀ x₁ z₁ x₂ z₂ : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    reset0 n y₀ (reset0 n y₁ (reset0 n y₂
      (injStep P₃ y₂ W₂ x₂ z₂ u₃ (injStep P₂ y₁ W₁ x₁ z₁ u₂ (injStep P₁ y₀ W₀ x₀ z₀ u₁ ρ))))) =
      (1 / 64 : ℂ) • ((injQ P₃ u₃ * (injQ P₂ u₂ * injQ P₁ u₁)) *
        reset0 n y₀ (reset0 n y₁ (reset0 n y₂ ρ)) * (injQ P₃ u₃ * (injQ P₂ u₂ * injQ P₁ u₁))ᴴ) := by
  have hQ := fun (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (w : Fin n) (h : OffWire n w P)
      (u : Bool) ↦ offWire_Q w h (injPhase u)
  rw [inject_density' y₂ h₃ h₃2 W₂ hW₂, reset0_smul, reset0_smul,
    reset0_conj (hQ P₃ y₁ h₃1 u₃) (OffWire.conjTranspose (hQ P₃ y₁ h₃1 u₃)),
    reset0_conj (hQ P₃ y₀ h₃0 u₃) (OffWire.conjTranspose (hQ P₃ y₀ h₃0 u₃))]
  rw [reset0_injStep h12 h₂2 hW₁, inject_density' y₁ h₂ h₂1 W₁ hW₁, reset0_smul,
    reset0_conj (hQ P₂ y₀ h₂0 u₂) (OffWire.conjTranspose (hQ P₂ y₀ h₂0 u₂))]
  rw [reset0_injStep h02 h₁2 hW₀, reset0_injStep h01 h₁1 hW₀,
    inject_density' y₀ h₁ h₁0 W₀ hW₀]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]
  congr 1
  norm_num

end hadamard

/-! ## §9. A fan-out: controlled operators sharing a control (`fuse-fanout`) -/

section fan

variable {n : Nat}

/-- **Controlled operators sharing a control compose to one controlled product**: for an
involution `A` and operators commuting with it, `∏ (Π₊(A) + Π₋(A) B) = Π₊(A) + Π₋(A) ∏ B`.  The
cross terms vanish because `Π₊ Π₋ = 0`, and `Π₋` is idempotent. -/
theorem fan_op {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : A * A = 1) :
    ∀ Bs : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), (∀ B ∈ Bs, B * A = A * B) →
      (Bs.map fun B ↦ eigP A + eigM A * B).prod = eigP A + eigM A * Bs.prod
  | [], _ => by
      simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
      exact eigP_add_eigM.symm
  | B :: Bs, h => by
      have ih := fan_op hA Bs (fun C hC ↦ h C (List.mem_cons_of_mem _ hC))
      have hB : B * A = A * B := h B (List.mem_cons_self ..)
      have hBm : B * eigM A = eigM A * B := by
        simp only [eigM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, Matrix.one_mul, hB]
      have hBp : B * eigP A = eigP A * B := by
        simp only [eigP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul, hB]
      have t1 : eigP A * (eigM A * Bs.prod) = 0 := by
        rw [← Matrix.mul_assoc, eigP_eigM hA, Matrix.zero_mul]
      have t2 : eigM A * B * eigP A = 0 := by
        rw [Matrix.mul_assoc, hBp, ← Matrix.mul_assoc, eigM_eigP hA, Matrix.zero_mul]
      have t3 : eigM A * B * (eigM A * Bs.prod) = eigM A * (B * Bs.prod) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBm, Matrix.mul_assoc,
          ← Matrix.mul_assoc (eigM A) (eigM A), eigM_idem hA]
      rw [List.map_cons, List.prod_cons, List.prod_cons, ih, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, eigP_idem hA, t1, t2, t3, add_zero, zero_add]

end fan

end FormalRV.Compile.Passes.Fusion
