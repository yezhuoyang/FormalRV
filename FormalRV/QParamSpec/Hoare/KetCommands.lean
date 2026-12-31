import FormalRV.QParamSpec.Hoare.Kets

/-!
# The commands of a `.prog` program, on kets

The statements of the source language that are not one gate of the core, each as a command with its
rule on kets:

* `phase q k` is `Rz(q, k)`, the phase `turn k = e^(-iπ/2^k)` on `|1⟩`, and `cphase a b k` the same
  phase where both wires hold 1 (`CZ(a, b)` for `k = 0`);
* `measureInto q r` is `measure q ↦ c[j]`, where wire `r` holds the record `c[j]`;
* `onRecord r C` is `when c[j]: C`.

`FormalRV/QParamSpec/Hoare/KetProgram.lean` reads a program into these commands.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Core
open FormalRV.Core.BaseCom (c_eval)
open FormalRV.Core.BaseUCom (proj)
open Matrix

variable {dim : Nat}

/-! ## Phases -/

/-- The phase `e^(-iπ/2^k)` of the gate `Rz(q, k)`. -/
noncomputable def turn (k : Nat) : ℂ := Complex.exp ((-(Real.pi / 2 ^ k) : ℝ) * Complex.I)

theorem turn_zero : turn 0 = -1 := by
  rw [turn, show ((-(Real.pi / 2 ^ 0) : ℝ) * Complex.I : ℂ) = -(Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- Two turns by half an angle make the turn. -/
theorem turn_succ_sq (k : Nat) : turn (k + 1) * turn (k + 1) = turn k := by
  rw [turn, ← Complex.exp_add, turn]
  congr 1
  push_cast
  ring

theorem turn_one : turn 1 = -Complex.I := by
  rw [turn, ← Complex.exp_neg_pi_div_two_mul_I]
  congr 1
  push_cast
  ring

theorem turn_two : turn 2 = -(omega * Complex.I) := by
  have h : turn 2 * omega = 1 := by
    rw [turn, omega, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  linear_combination (-(omega * Complex.I)) * h + (turn 2 * Complex.I) * omega_sq
    + turn 2 * Complex.I_sq

/-- The gate `Rz(q, k)`. -/
noncomputable def phase (q k : Nat) : BaseUCom dim := BaseUCom.Rz (-(Real.pi / 2 ^ k)) q

/-- The gate `Rz(b, k)` controlled by wire `a`, as the core compiles it. -/
noncomputable def cphase (a b k : Nat) : BaseUCom dim :=
  let θ : ℝ := -(Real.pi / 2 ^ k)
  UCom.seq (BaseUCom.Rz (θ / 2) a) (UCom.seq (BaseUCom.CNOT a b)
    (UCom.seq (BaseUCom.Rz (-(θ / 2)) b) (UCom.seq (BaseUCom.CNOT a b) (BaseUCom.Rz (θ / 2) b))))

theorem acts_phase {q : Nat} (hq : q < dim) (k : Nat) :
    Acts (uc_eval (phase q k : BaseUCom dim)) 0 fun b ↦ [(cond (wire b q) (turn k) 1, b)] := by
  intro b _
  rw [ket, phase, f_to_vec_Rz_uc_eval dim q hq, ← ket, ← ket_eq_kets, turn]
  cases wire b q <;> rfl

theorem acts_cphase {a b : Nat} (ha : a < dim) (hb : b < dim) (hab : a ≠ b) (k : Nat) :
    Acts (uc_eval (cphase a b k : BaseUCom dim)) 0
      fun w ↦ [(cond (wire w a && wire w b) (turn k) 1, w)] := by
  intro w _
  have at_b (f : Nat → Bool) (v : Bool) : update f b v b = v := by simp [update]
  have at_a (f : Nat → Bool) (v : Bool) : update f b v a = f a := by simp [update, hab]
  have twice (v : Bool) : update (update (wire w) b v) b (wire w b) = wire w := by
    funext i
    by_cases h : i = b <;> simp [update, h]
  simp only [ket, cphase, uc_eval_seq, Matrix.mul_assoc, f_to_vec_Rz_uc_eval dim _ ha,
    f_to_vec_Rz_uc_eval dim _ hb, Matrix.mul_smul, f_to_vec_CNOT_proved dim a b _ ha hb hab]
  simp only [at_a, at_b, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, twice, smul_smul]
  rw [← ket, ← ket_eq_kets, turn]
  congr 1
  cases wire w a <;> cases wire w b <;> simp [← Complex.exp_add]
  ring_nf

/-! ## Records -/

/-- Measure wire `q` and write the outcome to the record wire `r`, which holds 0 before. -/
noncomputable def measureInto (q r : Nat) : BaseCom dim := com{ if measure q then BaseUCom.X r else skip end }

/-- Run `C` when the record wire `r` holds 1. -/
noncomputable def onRecord (r : Nat) (C : BaseCom dim) : BaseCom dim := com{ if measure r then C else skip end }

/-- What outcome `v` of `measureInto q r` does to a ket: the projection, and the write. -/
noncomputable def outcome (q r dim : Nat) (v : Bool) : Square dim :=
  cond v (uc_eval (BaseUCom.X r : BaseUCom dim) * proj q dim true) (proj q dim false)

theorem acts_outcome_one {q r : Nat} (hq : q < dim) (hr : r < dim) :
    Acts (outcome q r dim true) 0
      fun b ↦ cond (wire b q) [(1, b.set r (!wire b r))] [] := by
  intro b hb
  rw [outcome, Bool.cond_true, Matrix.mul_assoc, acts_proj hq true b hb]
  beta_reduce
  cases wire b q
  · simp [kets]
  · simpa [kets] using acts_X hr b hb

theorem acts_outcome_zero {q r : Nat} (hq : q < dim) :
    Acts (outcome q r dim false) 0 fun b ↦ cond (wire b q) [] [(1, b)] := by
  intro b hb
  rw [outcome, Bool.cond_false, acts_proj hq false b hb]
  beta_reduce
  cases wire b q <;> rfl

namespace Triple

/-- The rule for `measure q ↦ c[j]`: outcome 1 and outcome 0 each leave their own kets, and the
record of these kets holds the outcome. -/
theorem measureInto {q r : Nat} {Ψ Ψ₁ Ψ₀ : List (Ket dim)}
    (one : Takes (outcome q r dim true) Ψ Ψ₁) (zero : Takes (outcome q r dim false) Ψ Ψ₀) :
    {{ Ensemble Ψ }} (measureInto q r) {{ Ensemble (Ψ₁ ++ Ψ₀) }} := by
  rintro ρ rfl
  have h₁ := one.conj
  have h₀ := zero.conj
  simp only [outcome, Bool.cond_true, Bool.cond_false, Matrix.conjTranspose_mul, Matrix.mul_assoc] at h₁ h₀
  simp only [Ensemble, List.map_append, List.sum_append, ← h₁, ← h₀]
  simp only [Hoare.measureInto, BaseCom.c_eval_meas, BaseCom.c_eval, Matrix.mul_assoc]

/-- The rule for `when c[j]: C`: the kets whose record holds 1 go through `C`, and the others
stay as they are. -/
theorem onRecord {r : Nat} {C : BaseCom dim} {Ψ Ψ₁ Ψ₀ Φ₁ : List (Ket dim)}
    (one : Takes (proj r dim true) Ψ Ψ₁) (zero : Takes (proj r dim false) Ψ Ψ₀)
    (h : {{ Ensemble Ψ₁ }} C {{ Ensemble Φ₁ }}) :
    {{ Ensemble Ψ }} (onRecord r C) {{ Ensemble (Φ₁ ++ Ψ₀) }} :=
  outcomes one zero h (skip _)

end Triple

end FormalRV.QParamSpec.Hoare
