/-
  FormalRV.Core.ControlCompile — the control-compiler SURFACE for `BaseUCom`.

  THE CLAIM BEING ORGANISED (not re-proved): the base alphabet {R, CNOT} is
  CLOSED under adding one control.  The compiler itself has been in the tree
  since the QPE port — REUSED here, never re-derived:

    `BaseUCom.control q : BaseUCom dim → BaseUCom dim`   (Core/UnitaryOps.lean:991)
       seq  c₁ c₂        ↦ seq (control q c₁) (control q c₂)
       app1 (R θ φ λ) t  ↦ controlled_R q t θ φ λ        (Core/UnitaryOps.lean:968 —
                            the Barenco/Nielsen–Chuang ABC decomposition WITH the
                            control-wire phase `Rz ((φ+λ)/2) q`; validated
                            numerically in .recycle_design/validate_control_abc.py,
                            including the negative control showing the phase arm
                            is load-bearing: dropping it fails exactly on the
                            cases with e^{i(φ+λ)/2} ≠ 1)
       app2 CNOT a b     ↦ CCX q a b                      (the proved 15-gate tree)
       app3 _            ↦ SKIP                            (vacuous: `BaseUnitary 3`
                                                            is uninhabited)

    TOTAL, structural, no fuel, no ancilla.

  ADEQUACY is already proved in `QPE/ControlledGates.lean:907`
  (`FormalRV.SQIRPort.uc_eval_control_eq_proj_decomp`):

      uc_eval (control q c) = pad_u dim q proj0 + pad_u dim q proj1 * uc_eval c

  under `q < dim`, `is_fresh q c`, `WellTyped dim c`.  Its support-list phrasing
  (`q ∉ u.support`) lives in `QPE/ControlCompileAdequacy.lean` — it cannot live
  here because layering rule R5 keeps `Core.*` imports inside `Core.*`, and the
  adequacy proof sits in `QPE/`.

  THIS file adds the pieces that were genuinely missing:
    §1  `UCom.support` — the wire footprint as a `List Nat`, plus the bridge
        `not_mem_support_iff_is_fresh` connecting `q ∉ u.support` to the
        `is_fresh` hypothesis the shipped adequacy theorem consumes.
    §2  Anti-vacuity: the compiled term is never the input term (constructor-
        level witness; the count-level version is `Resource/ControlCount.lean`).
    §3  THE FALSIFICATION WITNESS: with the control placed ON a support wire
        (`control 0 (Z 0)` at dim 1 — the `ctrl q (X q)` shape with a diagonal
        body, which keeps every non-CNOT step of the walk scalar) the projector
        formula is FALSE.  The freshness hypothesis is load-bearing, not decor.
-/
import FormalRV.Core.UnitaryOps
import FormalRV.Core.PadAction

namespace FormalRV.Framework

open BaseUCom

/-! ## §1 — the wire footprint `support`, and its bridge to `is_fresh` -/

/-- Wire footprint of a `UCom`, as a `List Nat` (with multiplicity; only
    membership is ever used).  `q ∉ u.support` is the hypothesis shape the
    control compiler's adequacy statement uses; the bridge to the repo's
    existing `is_fresh` predicate is `not_mem_support_iff_is_fresh`. -/
def UCom.support {U : Nat → Type} {dim : Nat} : UCom U dim → List Nat
  | UCom.seq a b      => a.support ++ b.support
  | UCom.app1 _ n     => [n]
  | UCom.app2 _ m n   => [m, n]
  | UCom.app3 _ a b c => [a, b, c]

@[simp] theorem UCom.support_seq {U : Nat → Type} {dim : Nat} (a b : UCom U dim) :
    (UCom.seq a b).support = a.support ++ b.support := rfl

@[simp] theorem UCom.support_app1 {U : Nat → Type} {dim : Nat} (u : U 1) (n : Nat) :
    (UCom.app1 u n : UCom U dim).support = [n] := rfl

@[simp] theorem UCom.support_app2 {U : Nat → Type} {dim : Nat} (u : U 2) (m n : Nat) :
    (UCom.app2 u m n : UCom U dim).support = [m, n] := rfl

/-- `q ∉ support u` is EXACTLY the freshness (`is_fresh q u`) that the shipped
    adequacy theorem `SQIRPort.uc_eval_control_eq_proj_decomp` consumes. -/
theorem not_mem_support_iff_is_fresh {dim : Nat} (q : Nat) (u : BaseUCom dim) :
    q ∉ u.support ↔ is_fresh q u := by
  induction u with
  | seq a b iha ihb =>
      show ¬(q ∈ a.support ++ b.support) ↔ is_fresh q a ∧ is_fresh q b
      rw [List.mem_append, not_or]
      exact and_congr iha ihb
  | app1 u n => simp [UCom.support, is_fresh]
  | app2 u m n => simp [UCom.support, is_fresh, not_or]
  | app3 u a b c => simp [UCom.support, is_fresh, not_or]

/-! ## §2 — anti-vacuity: the compiler is not the identity map -/

/-- The compiled term is a different term: controlling an `X` produces the
    6-gate `controlled_R` sequence, not the input gate.  (The generic count
    inequality `gateCountU u < gateCountU (control q u)` — every compile
    strictly grows the term, so `control q u ≠ u` for EVERY `u` — lives in
    `Resource/ControlCount.lean`, where the counters are allowed to live.) -/
theorem control_X_ne_X : (control 0 (X 1) : BaseUCom 2) ≠ X 1 := by
  intro h
  rw [show (X 1 : BaseUCom 2) = UCom.app1 (BaseUnitary.R Real.pi 0 Real.pi) 1 from rfl,
      control_app1_R] at h
  unfold controlled_R BaseUCom.Rz at h
  cases h

/-- The compiled CNOT arm IS the shipped named Toffoli tree (definitional; the
    named-gate content of the compiled term is then e.g. its 6 CNOTs — counted
    in `Resource/ControlCount.lean`). -/
theorem control_CNOT_eq_CCX (q m n : Nat) :
    (control q (CNOT m n) : BaseUCom 8) = CCX q m n := control_CNOT q m n

/-! ## §3 — the falsification witness: control ON a support wire

The adequacy formula
`uc_eval (control q u) = pad_u q proj0 + pad_u q proj1 * uc_eval u`
FAILS when `q ∈ u.support`.  Witness: `q = 0`, `u = Z 0`, `dim = 1` (the
`ctrl q (X q)` shape; the body is the diagonal `Z` so that every non-CNOT step
of the basis walk is a scalar).  Applied to |0⟩:

  the compiled circuit sends   |0⟩ ↦ |0⟩ + |1⟩   (the degenerate `CNOT 0 0`
  factor `pad_ctrl 1 0 0 σx = proj0 + proj1·σx` is the non-unitary matrix
  [[1,0],[1,0]], which the self-controlled walk exposes), while

  the projector formula sends  |0⟩ ↦ |0⟩.

Amplitude of |1⟩: 1 ≠ 0.  Hence the two matrices differ. -/

section FalsificationWitness

/-- |0⟩ on one qubit, as `f_to_vec`. -/
private noncomputable abbrev v0 : Matrix (Fin (2^1)) (Fin 1) ℂ :=
  f_to_vec 1 (fun _ => false)

/-- |1⟩ on one qubit, as `f_to_vec`. -/
private noncomputable abbrev v1 : Matrix (Fin (2^1)) (Fin 1) ℂ :=
  f_to_vec 1 (update (fun _ => false) 0 true)

private theorem h01 : (0 : Nat) < 1 := Nat.zero_lt_one

/-- The degenerate self-target CNOT sends |0⟩ to |0⟩ + |1⟩. -/
private theorem cnot00_v0 :
    uc_eval (CNOT 0 0 : BaseUCom 1) * v0 = v0 + v1 := by
  show pad_ctrl 1 0 0 σx * v0 = v0 + v1
  unfold pad_ctrl
  rw [Matrix.add_mul, Matrix.mul_assoc,
      pad_u_σx_on_f_to_vec 1 0 h01 (fun _ => false),
      pad_u_proj0_on_f_to_vec 1 0 h01 (fun _ => false),
      pad_u_proj1_on_f_to_vec 1 0 h01 (update (fun _ => false) 0 (!(fun _ => false) 0))]
  simp

/-- The degenerate self-target CNOT annihilates |1⟩. -/
private theorem cnot00_v1 :
    uc_eval (CNOT 0 0 : BaseUCom 1) * v1 = 0 := by
  show pad_ctrl 1 0 0 σx * v1 = 0
  unfold pad_ctrl
  rw [Matrix.add_mul, Matrix.mul_assoc,
      pad_u_σx_on_f_to_vec 1 0 h01 (update (fun _ => false) 0 true),
      pad_u_proj0_on_f_to_vec 1 0 h01 (update (fun _ => false) 0 true),
      pad_u_proj1_on_f_to_vec 1 0 h01
        (update (update (fun _ => false) 0 true) 0 (!(update (fun _ => false) 0 true) 0))]
  simp

/-- A diagonal `Rz θ` fixes |0⟩. -/
private theorem rz_v0 (θ : ℝ) :
    pad_u 1 0 (rotation 0 0 θ) * v0 = v0 := by
  rw [f_to_vec_Rz_proved 1 0 h01 θ (fun _ => false)]
  simp

/-- A diagonal `Rz θ` scales |1⟩ by `e^{iθ}`. -/
private theorem rz_v1 (θ : ℝ) :
    pad_u 1 0 (rotation 0 0 θ) * v1
      = Complex.exp ((θ : ℂ) * Complex.I) • v1 := by
  rw [f_to_vec_Rz_proved 1 0 h01 θ (update (fun _ => false) 0 true)]
  simp

/-- **The compiled self-controlled circuit's action on |0⟩** is |0⟩ + |1⟩. -/
private theorem lhs_action :
    uc_eval (control 0 (Z 0) : BaseUCom 1) * v0 = v0 + v1 := by
  rw [show (Z 0 : BaseUCom 1) = UCom.app1 (BaseUnitary.R 0 0 Real.pi) 0 from rfl,
      control_app1_R]
  unfold controlled_R BaseUCom.Rz BaseUCom.U_Rz
  simp only [uc_eval, ueval_r]
  -- normalize the two non-`Rz`-shaped rotation angles: -0/2 = 0 and 0/2 = 0
  rw [show ((-0 : ℝ)/2) = (0 : ℝ) by norm_num, show ((0 : ℝ)/2) = (0 : ℝ) by norm_num]
  -- right-associate onto the state and walk gate by gate
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [rz_v0 ((0 + Real.pi)/2), rz_v0 ((Real.pi - 0)/2), cnot00_v0,
      Matrix.mul_add, rz_v0 (-(0 + Real.pi)/2), rz_v1 (-(0 + Real.pi)/2),
      Matrix.mul_add, cnot00_v0, Matrix.mul_smul, cnot00_v1]
  simp only [smul_zero, add_zero, Matrix.mul_add]
  rw [rz_v0 0, rz_v1 0]
  simp

/-- **The projector formula's action on |0⟩** is |0⟩. -/
private theorem rhs_action :
    (pad_u 1 0 proj0 + pad_u 1 0 proj1 * uc_eval (Z 0 : BaseUCom 1)) * v0 = v0 := by
  have hz : uc_eval (Z 0 : BaseUCom 1) * v0 = v0 := by
    show pad_u 1 0 (rotation 0 0 Real.pi) * v0 = v0
    exact rz_v0 Real.pi
  rw [Matrix.add_mul, Matrix.mul_assoc, hz,
      pad_u_proj0_on_f_to_vec 1 0 h01 (fun _ => false),
      pad_u_proj1_on_f_to_vec 1 0 h01 (fun _ => false)]
  simp

/-- **THE FALSIFICATION WITNESS.**  At `q ∈ u.support` (here `q = 0`,
    `u = Z 0`) the projector-decomposition formula for the compiled control is
    FALSE.  So the `q ∉ u.support` (= `is_fresh q u`) hypothesis of the
    adequacy theorem is load-bearing. -/
theorem control_formula_fails_on_support_wire :
    uc_eval (control 0 (Z 0) : BaseUCom 1)
      ≠ pad_u 1 0 proj0 + pad_u 1 0 proj1 * uc_eval (Z 0 : BaseUCom 1) := by
  intro hEq
  have hact : v0 + v1 = v0 := by
    rw [← lhs_action, hEq, rhs_action]
  have hentry : (v0 + v1) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
      = v0 ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ := by rw [hact]
  rw [Matrix.add_apply] at hentry
  simp only [v0, v1, f_to_vec_apply, funbool_to_nat_succ, funbool_to_nat_zero,
             update_eq] at hentry
  norm_num at hentry

/-- The wire of the witness IS in the body's support (the hypothesis the
    witness violates, checked syntactically). -/
theorem witness_wire_mem_support : 0 ∈ (Z 0 : BaseUCom 1).support := by
  simp [BaseUCom.Z]

end FalsificationWitness

end FormalRV.Framework
