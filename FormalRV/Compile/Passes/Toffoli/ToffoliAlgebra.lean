import FormalRV.Compile.Passes.Ccz.CczKind

/-!
# The algebra of `fuse-toffoli`

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.12.  ppmc writes `CCX(a, b, t)` as the quarters
and `CCZ` of `[Q(Z_t)] Q(X_t) Z_t CCZ(a, b, t) Q(X_t) [Q(Z_t)]`; R1 (`fuse-toffoli`) lays it out
as the teleported `CCZ` with the factor `X_t`, which is `CCX`.  In time order
`Q(X_t) Z_t CCZ Q(X_t) = i · Q(Z_t)⁻¹ CCX Q(Z_t)⁻¹`, so a present bracket cancels and an absent
one leaves a negative quarter.

Every operator here acts on the target wire `t`, controlled by the projector `E` on which both
`Z_a` and `Z_b` read `-1`: it is `A` on `t` where `E` holds and `B` where it does not (`mix2`).
Such operators multiply componentwise, so the identity is two identities of `2 × 2` matrices.

* `mix2_mul`, `mix2_same`, `ccz3_mix2`: the form.
* `quarter_ccz` (**the identity**), `injQ_inv`: the quarters.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix
open FormalRV.Compile.Passes.WireView
open FormalRV.Framework.EightTToCCZ (cczPhase)

variable {n : Nat}

/-! ## §1. Operators controlled by a projector -/

/-- `A` on the wire `t` where `E` holds, `B` where it does not. -/
noncomputable def mix2 (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (t : Fin n)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  E * wireOp n t A + (1 - E) * wireOp n t B

section mix

variable {E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {t : Fin n}

theorem mix2_mul (hE : E * E = E) (hEt : OffWire n t E) (A B A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    mix2 E t A B * mix2 E t A₂ B₂ = mix2 E t (A * A₂) (B * B₂) := by
  have h1 : ∀ U, wireOp n t U * E = E * wireOp n t U := fun U ↦ hEt U
  have h2 : ∀ U, wireOp n t U * (1 - E) = (1 - E) * wireOp n t U := fun U ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, h1]
  have hE1 : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hE, sub_self]
  have h1E : (1 - E) * E = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hE, sub_self]
  have h11 : (1 - E) * (1 - E) = 1 - E := by
    rw [Matrix.sub_mul, Matrix.one_mul, hE1, sub_zero]
  have k : ∀ (P Q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (U V : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ W, wireOp n t W * Q = Q * wireOp n t W) →
      P * wireOp n t U * (Q * wireOp n t V) = (P * Q) * wireOp n t (U * V) := by
    intro P Q U V hQ
    rw [← wireOp_mul_same, Matrix.mul_assoc, ← Matrix.mul_assoc (wireOp n t U), hQ]
    simp only [Matrix.mul_assoc]
  simp only [mix2, Matrix.add_mul, Matrix.mul_add]
  rw [k E E A A₂ h1, k E (1 - E) A B₂ h2, k (1 - E) E B A₂ h1, k (1 - E) (1 - E) B B₂ h2, hE, hE1,
    h1E, h11, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add]

theorem mix2_same (A : Matrix (Fin 2) (Fin 2) ℂ) : mix2 E t A A = wireOp n t A := by
  rw [mix2, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

theorem mix2_smul (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    c • mix2 E t A B = mix2 E t (c • A) (c • B) := by
  simp only [mix2, wireOp_smul, Matrix.mul_smul, smul_add]

end mix

/-! ## §2. `CCZ` and `CCX` in the controlled form -/

theorem eproj_wireOp (w : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) :
    eproj (wireOp n w U) b =
      wireOp n w (if b then (1 / 2 : ℂ) • (1 - U) else (1 / 2 : ℂ) • (1 + U)) := by
  cases b
  · exact eigP_wireOp w U
  · exact eigM_wireOp w U

/-- `CCZ` on the signs of `Z_a`, `Z_b` and an involution `σ` on the wire `t`: `σ` where both
controls read `-1`, the identity elsewhere. -/
theorem ccz3_mix2 {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    ccz3 (zW a) (zW b) (wireOp n t σ) =
      mix2 (eproj (zW a) true * eproj (zW b) true) t σ 1 := by
  have hA := eproj_sum (zW a)
  have hB := eproj_sum (zW b)
  have hsplit : ∀ p q : Bool, (∑ r : Bool, cczPhase p q r • eproj (wireOp n t σ) r) =
      wireOp n t (if p && q then σ else 1) := by
    intro p q
    rw [Fintype.sum_bool, eproj_wireOp, eproj_wireOp, ← wireOp_smul, ← wireOp_smul,
      ← wireOp_add]
    congr 1
    cases p <;> cases q <;> simp [cczPhase] <;> module
  have hdiag : ccz3 (zW a) (zW b) (wireOp n t σ) =
      ∑ p : Bool, ∑ q : Bool, eproj (zW a) p * eproj (zW b) q *
        (∑ r : Bool, cczPhase p q r • eproj (wireOp n t σ) r) := by
    simp only [ccz3, diag3, E3, Matrix.mul_sum, Matrix.mul_smul]
  rw [hdiag]
  simp only [hsplit, Fintype.sum_bool, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, ite_true, Bool.false_eq_true, ite_false, Matrix.mul_one, mix2, wireOp_one]
  have hsum : eproj (zW a) true * eproj (zW b) false + eproj (zW a) false * eproj (zW b) true +
      eproj (zW a) false * eproj (zW b) false =
      1 - eproj (zW a) true * eproj (zW b) true := by
    have h := congrArg₂ (· * ·) hA hB
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul] at h
    rw [← h]
    abel
  rw [← hsum]
  abel

/-- The projector on which both controls read `-1`. -/
theorem eproj2_idem {a b : Fin n} (hab : a ≠ b) :
    eproj (zW a) true * eproj (zW b) true * (eproj (zW a) true * eproj (zW b) true) =
      eproj (zW a) true * eproj (zW b) true := by
  have hc := eproj_comm (P := zW a) (Q := zW b) (WireView.wireOp_comm (Ne.symm hab) _ _) true true
  calc _ = eproj (zW a) true * (eproj (zW b) true * eproj (zW a) true) * eproj (zW b) true := by
        simp only [Matrix.mul_assoc]
    _ = eproj (zW a) true * eproj (zW a) true * (eproj (zW b) true * eproj (zW b) true) := by
        rw [hc]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [eproj_mul_eproj (Fusion.wireOp_pauliZ_sq a), eproj_mul_eproj (Fusion.wireOp_pauliZ_sq b)]
        simp

theorem offWire_eproj2 {a b t : Fin n} (hat : a ≠ t) (hbt : b ≠ t) :
    OffWire n t (eproj (zW a) true * eproj (zW b) true) :=
  OffWire.mul (offWire_eproj (offWire_wireOp hat _) true) (offWire_eproj (offWire_wireOp hbt _) true)

/-! ## §3. The identity -/

/-- A quarter on `σ` on one wire. -/
noncomputable def qm (σ : Matrix (Fin 2) (Fin 2) ℂ) (u : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + σ) + injPhase u • ((1 / 2 : ℂ) • (1 - σ))

theorem injQ_qm (w : Fin n) (σ : Matrix (Fin 2) (Fin 2) ℂ) (u : Bool) :
    injQ (wireOp n w σ) u = wireOp n w (qm σ u) := injQ_wireOp w σ u

theorem qm_inv : qm (FormalRV.BQCode.Pauli.Z).toMatrix false *
    qm (FormalRV.BQCode.Pauli.Z).toMatrix true = 1 := by
  rw [pauliZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qm, injPhase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-- **`Q(Z)` and the negative quarter are inverse.** -/
theorem injQ_inv (w : Fin n) :
    injQ (zW w) false * injQ (zW w) true = 1 := by
  rw [injQ_qm, injQ_qm, wireOp_mul_same, qm_inv, wireOp_one]

theorem qm_inv₂ : qm (FormalRV.BQCode.Pauli.Z).toMatrix true *
    qm (FormalRV.BQCode.Pauli.Z).toMatrix false = 1 := by
  rw [pauliZ_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qm, injPhase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-- …and in the other order. -/
theorem injQ_inv₂ (w : Fin n) : injQ (zW w) true * injQ (zW w) false = 1 := by
  rw [injQ_qm, injQ_qm, wireOp_mul_same, qm_inv₂, wireOp_one]

theorem qm_id₁ :
    qm (FormalRV.BQCode.Pauli.X).toMatrix false * (FormalRV.BQCode.Pauli.Z).toMatrix *
        (FormalRV.BQCode.Pauli.Z).toMatrix * qm (FormalRV.BQCode.Pauli.X).toMatrix false =
      Complex.I • (qm (FormalRV.BQCode.Pauli.Z).toMatrix true * (FormalRV.BQCode.Pauli.X).toMatrix *
        qm (FormalRV.BQCode.Pauli.Z).toMatrix true) := by
  rw [pauliZ_eq, pauliX_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qm, injPhase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem qm_id₂ :
    qm (FormalRV.BQCode.Pauli.X).toMatrix false * 1 * (FormalRV.BQCode.Pauli.Z).toMatrix *
        qm (FormalRV.BQCode.Pauli.X).toMatrix false =
      Complex.I • (qm (FormalRV.BQCode.Pauli.Z).toMatrix true * 1 *
        qm (FormalRV.BQCode.Pauli.Z).toMatrix true) := by
  rw [pauliZ_eq, pauliX_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qm, injPhase, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-- **The identity** (`fuse-toffoli`): in time order `Q(X_t) Z_t CCZ(a, b, t) Q(X_t)` is
`i · Q(Z_t)⁻¹ CCX(a, b, t) Q(Z_t)⁻¹`, the rightmost factor first. -/
theorem quarter_ccz {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    injQ (wireOp n t (FormalRV.BQCode.Pauli.X).toMatrix) false *
        ccz3 (zW a) (zW b) (zW t) * zW t *
        injQ (wireOp n t (FormalRV.BQCode.Pauli.X).toMatrix) false =
      Complex.I • (injQ (zW t) true *
        ccz3 (zW a) (zW b) (wireOp n t (FormalRV.BQCode.Pauli.X).toMatrix) * injQ (zW t) true) := by
  have hE := eproj2_idem hab
  have hEt := offWire_eproj2 hat hbt
  set E := eproj (zW a) true * eproj (zW b) true with hEdef
  have hm : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, wireOp n t A = mix2 E t A A :=
    fun A ↦ (mix2_same A).symm
  rw [show zW t = wireOp n t (FormalRV.BQCode.Pauli.Z).toMatrix from rfl, ccz3_mix2 hab hat hbt,
    ccz3_mix2 hab hat hbt, injQ_qm, injQ_qm, hm (qm _ false), hm (qm _ true),
    hm (FormalRV.BQCode.Pauli.Z).toMatrix, mix2_mul hE hEt, mix2_mul hE hEt, mix2_mul hE hEt,
    mix2_mul hE hEt, mix2_mul hE hEt, mix2_smul, qm_id₁, qm_id₂]

end FormalRV.Compile.Passes.Fusion
