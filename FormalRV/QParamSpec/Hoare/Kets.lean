import FormalRV.QParamSpec.Hoare
import FormalRV.Core.GateDecompositions
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Hoare logic on kets

A physicist follows a small circuit by writing the ket after every gate. This module makes that a
Hoare proof:

* `ket dim b` is the basis ket of the bits `b`, wire 0 first, and `kets dim k T` the superposition
  `1/√2^k · ∑ c |b⟩` over the pairs `(c, b)` of `T`;
* `Ensemble Ψ` holds of the state `∑ |ψ⟩⟨ψ|` over the kets `ψ` of `Ψ`. After measurements there is
  one ket for every sequence of outcomes; its squared norm is the probability of these outcomes;
* `Triple.unitary` and `Triple.outcomes` are the rules for a gate and for a measurement. Their
  premises are equations between kets.

`FormalRV/QParamSpec/Hoare/KetTactic.lean` finds and proves the ket after every command.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Core
open FormalRV.Core.BaseCom (c_eval)
open FormalRV.Core.BaseUCom (proj)
open Matrix

/-- Column vectors on `dim` wires. -/
abbrev Ket (dim : Nat) := Matrix (Fin (2 ^ dim)) (Fin 1) ℂ

variable {dim : Nat}

/-! ## Superpositions -/

/-- The value of wire `i` in a list of bits; wires past its end hold 0. -/
def wire (b : List Bool) (i : Nat) : Bool := b.getD i false

/-- The basis ket `|b₀ b₁ …⟩`, with wire 0 first. -/
noncomputable def ket (dim : Nat) (b : List Bool) : Ket dim := f_to_vec dim (wire b)

/-- The superposition `1/√2^k · ∑ c |b⟩` over the pairs `(c, b)` of a list. -/
noncomputable def kets (dim k : Nat) (T : List (ℂ × List Bool)) : Ket dim :=
  (1 / (Real.sqrt 2 : ℂ)) ^ k • (T.map fun t ↦ t.1 • ket dim t.2).sum

/-- A list of bits written as a word: `bits!"010"` is `[false, true, false]`. -/
scoped macro "bits!" word:str : term => do
  let bits ← word.getString.toList.toArray.mapM fun
    | '0' => `(false)
    | '1' => `(true)
    | _ => Lean.Macro.throwErrorAt word "a word of bits has only 0 and 1"
  `(([$bits,*] : List Bool))

/-- The phase of the `T` gate, `e^(iπ/4)`. -/
noncomputable def omega : ℂ := Complex.exp (Complex.I * (Real.pi / 4))

theorem omega_sq : omega ^ 2 = Complex.I := by
  have quarter : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  rw [omega, ← Complex.exp_natCast_mul]
  refine (congrArg Complex.exp ?_).trans quarter
  push_cast
  ring

/-- `1/√2 · 1/√2 = 1/2`. -/
theorem sqrt_two_inv_sq : (1 / (Real.sqrt 2 : ℂ)) ^ 2 = 1 / 2 := by
  rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Two factors `1/√2` go into the coefficients. -/
theorem kets_halve (k : Nat) (T : List (ℂ × List Bool)) :
    kets dim (k + 2) T = kets dim k (T.map fun t ↦ (t.1 / 2, t.2)) := by
  simp only [kets, pow_add, sqrt_two_inv_sq, mul_smul, List.map_map]
  congr 1
  induction T with
  | nil => simp
  | cons t T ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, ih, Function.comp_apply, smul_smul]
      congr 2
      ring

/-- Superpositions with the same factor are equal when their sums are. -/
theorem sqrt_two_eq : (Real.sqrt 2 : ℂ) = omega - omega * Complex.I := by
  have h : omega = Real.sqrt 2 / 2 + Real.sqrt 2 / 2 * Complex.I := by
    rw [omega, mul_comm, show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast
    rfl
  rw [h]
  linear_combination (Real.sqrt 2 / 2 : ℂ) * Complex.I_sq

/-- A factor `√2 = ω - ωi` of the coefficients raises the power of `1/√2` by one. -/
theorem kets_root (k : Nat) (T : List (ℂ × List Bool)) :
    kets dim k T = kets dim (k + 1) (T.map fun t ↦ ((omega - omega * Complex.I) * t.1, t.2)) := by
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  have pulled : ((T.map fun t ↦ ((omega - omega * Complex.I) * t.1, t.2)).map
      fun t ↦ t.1 • ket dim t.2).sum
      = (Real.sqrt 2 : ℂ) • (T.map fun t ↦ t.1 • ket dim t.2).sum := by
    rw [← sqrt_two_eq]
    induction T with
    | nil => simp
    | cons t T ih => simp only [List.map_cons, List.sum_cons, smul_add, ih, mul_smul]
  rw [kets, kets, pulled, smul_smul, pow_succ, mul_assoc, one_div_mul_cancel h, mul_one]

theorem kets_congr {k : Nat} {T T' : List (ℂ × List Bool)}
    (h : (T.map fun t ↦ t.1 • ket dim t.2).sum = (T'.map fun t ↦ t.1 • ket dim t.2).sum) :
    kets dim k T = kets dim k T' := by rw [kets, kets, h]

/-- Equal coefficients make equal pairs. -/
theorem cons_congr {α : Type*} {a b : α} {l l' : List α} (h : a = b) (hl : l = l') :
    a :: l = b :: l' := by rw [h, hl]

theorem pairs_congr {c d : ℂ} (b : List Bool) {T T' : List (ℂ × List Bool)} (h : c = d)
    (rest : T = T') : (c, b) :: T = (d, b) :: T' := by rw [h, rest]

/-! ## Gates on superpositions -/

/-- A matrix sends the basis ket of `b` to the superposition `act b`, divided by `√2 ^ e`. -/
def Acts (A : Square dim) (e : Nat) (act : List Bool → List (ℂ × List Bool)) : Prop :=
  ∀ b, b.length = dim → A * ket dim b = kets dim e (act b)

/-- What a matrix does to basis kets it does to superpositions. -/
theorem Acts.mul_kets {A : Square dim} {e : Nat} {act : List Bool → List (ℂ × List Bool)}
    (hA : Acts A e act) (k : Nat) {T : List (ℂ × List Bool)}
    (hT : T.all fun t ↦ t.2.length == dim) :
    A * kets dim k T
      = kets dim (k + e) (T.flatMap fun t ↦ (act t.2).map fun s ↦ (t.1 * s.1, s.2)) := by
  simp only [kets, pow_add, mul_smul, Matrix.mul_smul]
  congr 1
  induction T with
  | nil => simp
  | cons t T ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hT
      rw [List.map_cons, List.sum_cons, Matrix.mul_add, ih hT.2, Matrix.mul_smul, hA _ hT.1,
        List.flatMap_cons, List.map_append, List.sum_append, smul_add, kets, smul_comm]
      congr 2
      induction act t.2 with
      | nil => simp
      | cons s l ih => simp [ih, smul_add, mul_smul]

theorem wire_set {b : List Bool} {q : Nat} (hq : q < b.length) (v : Bool) :
    wire (b.set q v) = update (wire b) q v := by
  funext i
  by_cases h : i = q
  · subst h; simp [wire, update, hq]
  · simp [wire, update, h, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

/-- One ket is a superposition. -/
theorem ket_eq_kets (c : ℂ) (b : List Bool) : c • ket dim b = kets dim 0 [(c, b)] := by simp [kets]

theorem acts_X {q : Nat} (hq : q < dim) :
    Acts (uc_eval (BaseUCom.X q : BaseUCom dim)) 0 fun b ↦ [(1, b.set q !wire b q)] := by
  intro b hb
  rw [ket, f_to_vec_X_uc_eval dim q hq, ← wire_set (hb ▸ hq), ← ket, ← ket_eq_kets, one_smul]

theorem acts_Z {q : Nat} (hq : q < dim) :
    Acts (uc_eval (BaseUCom.Z q : BaseUCom dim)) 0 fun b ↦ [(cond (wire b q) (-1) 1, b)] := by
  intro b _
  rw [ket, f_to_vec_Z_uc_eval dim q hq, ← ket, ← ket_eq_kets]
  cases wire b q <;> rfl

theorem acts_S {q : Nat} (hq : q < dim) :
    Acts (uc_eval (BaseUCom.S q : BaseUCom dim)) 0
      fun b ↦ [(cond (wire b q) Complex.I 1, b)] := by
  intro b _
  rw [ket, f_to_vec_S_uc_eval dim q hq, ← ket, ← ket_eq_kets]
  cases wire b q <;> rfl

theorem acts_SDAG {q : Nat} (hq : q < dim) :
    Acts (uc_eval (BaseUCom.SDAG q : BaseUCom dim)) 0
      fun b ↦ [(cond (wire b q) (-Complex.I) 1, b)] := by
  intro b _
  rw [ket, f_to_vec_SDAG_uc_eval dim q hq, ← ket, ← ket_eq_kets]
  cases wire b q <;> rfl

theorem acts_H {q : Nat} (hq : q < dim) :
    Acts (uc_eval (BaseUCom.H q : BaseUCom dim)) 1
      fun b ↦ [(1, b.set q false), (cond (wire b q) (-1) 1, b.set q true)] := by
  intro b hb
  have hs : (Real.sqrt 2 / 2 : ℂ) = 1 / (Real.sqrt 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := fun h ↦ by rw [h] at h2; norm_num at h2
    field_simp
    rw [pow_two, h2]
  rw [ket, f_to_vec_H_uc_eval dim q hq, ← wire_set (hb ▸ hq), ← wire_set (hb ▸ hq), ← ket,
    ← ket, hs]
  beta_reduce
  generalize wire b q = v
  cases v <;> simp [kets, smul_add]

theorem acts_T {q : Nat} (hq : q < dim) :
    Acts (uc_eval (BaseUCom.T q : BaseUCom dim)) 0 fun b ↦ [(cond (wire b q) omega 1, b)] := by
  intro b _
  rw [ket, f_to_vec_T_uc_eval dim q hq, ← ket, ← ket_eq_kets]
  cases wire b q <;> rfl

theorem acts_TDAG {q : Nat} (hq : q < dim) :
    Acts (uc_eval (BaseUCom.TDAG q : BaseUCom dim)) 0
      fun b ↦ [(cond (wire b q) (-(omega * Complex.I)) 1, b)] := by
  have inverse : Complex.exp (-(Complex.I * (Real.pi / 4))) = -(omega * Complex.I) := by
    rw [Complex.exp_neg, ← omega]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (-Complex.I) * omega_sq - Complex.I_sq
  intro b _
  rw [ket, f_to_vec_TDAG_uc_eval dim q hq, inverse, ← ket, ← ket_eq_kets]
  cases wire b q <;> rfl

theorem acts_CNOT {c t : Nat} (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    Acts (uc_eval (BaseUCom.CNOT c t : BaseUCom dim)) 0
      fun b ↦ [(1, b.set t (xor (wire b t) (wire b c)))] := by
  intro b hb
  rw [ket, f_to_vec_CNOT_proved dim c t _ hc ht hct, ← wire_set (hb ▸ ht), ← ket,
    ← ket_eq_kets, one_smul]

theorem acts_CCX {a b t : Nat} (ha : a < dim) (hb : b < dim) (ht : t < dim) (hab : a ≠ b)
    (hat : a ≠ t) (hbt : b ≠ t) :
    Acts (uc_eval (BaseUCom.CCX a b t : BaseUCom dim)) 0
      fun w ↦ [(1, w.set t (xor (wire w t) (wire w a && wire w b)))] := by
  intro w hw
  rw [ket, f_to_vec_CCX dim a b t _ ha hb ht hab hat hbt, ← wire_set (hw ▸ ht), ← ket,
    ← ket_eq_kets, one_smul]

/-- The projector on `|v⟩` of a wire keeps the kets that have `v` there. -/
theorem acts_proj {q : Nat} (hq : q < dim) (v : Bool) :
    Acts (proj q dim v) 0 fun b ↦ cond (wire b q == v) [(1, b)] [] := by
  intro b _
  rw [ket, f_to_vec_proj dim q hq v]
  cases h : wire b q == v
  · have h' : ¬ wire b q = v := by simpa using h
    simp [h', kets]
  · have h' : wire b q = v := by simpa using h
    simp [h', kets, ket]

/-! ## Ensembles -/

/-- The state is `∑ |ψ⟩⟨ψ|` over a list of kets: one for every sequence of outcomes so far. -/
def Ensemble (Ψ : List (Ket dim)) : Predicate dim := fun ρ ↦ ρ = (Ψ.map fun ψ ↦ ψ * ψᴴ).sum

/-- A matrix takes the kets of one list to those of another, in order; kets that vanish are left
out. -/
inductive Takes (A : Square dim) : List (Ket dim) → List (Ket dim) → Prop
  | nil : Takes A [] []
  | ket {ψ φ : Ket dim} {Ψ Φ : List (Ket dim)} (h : A * ψ = φ) (rest : Takes A Ψ Φ) :
      Takes A (ψ :: Ψ) (φ :: Φ)
  | vanishes {ψ : Ket dim} {Ψ Φ : List (Ket dim)} (h : A * ψ = 0) (rest : Takes A Ψ Φ) :
      Takes A (ψ :: Ψ) Φ

theorem Takes.conj {A : Square dim} {Ψ Φ : List (Ket dim)} (h : Takes A Ψ Φ) :
    A * (Ψ.map fun ψ ↦ ψ * ψᴴ).sum * Aᴴ = (Φ.map fun φ ↦ φ * φᴴ).sum := by
  have key (ψ : Ket dim) : A * (ψ * ψᴴ) * Aᴴ = (A * ψ) * (A * ψ)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  induction h with
  | nil => simp
  | ket h _ ih => simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul, ih, key, h]
  | vanishes h _ ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul, ih, key, h,
        Matrix.zero_mul, zero_add]

namespace Triple

/-- The rule for a gate: it takes every ket to its image. -/
theorem unitary {u : BaseUCom dim} {Ψ Φ : List (Ket dim)} (h : Takes (uc_eval u) Ψ Φ) :
    {{ Ensemble Ψ }} u {{ Ensemble Φ }} := by
  rintro ρ rfl
  exact h.conj

/-- A circuit of two parts runs them in turn. -/
theorem circuit {P Q R : Predicate dim} {u v : BaseUCom dim} (h₁ : {{ P }} u {{ Q }})
    (h₂ : {{ Q }} v {{ R }}) : {{ P }} (UCom.seq u v) {{ R }} := by
  intro ρ h
  have := h₂ _ (h₁ ρ h)
  simpa only [BaseCom.c_eval_embedU, uc_eval_seq, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    using this

/-- The rule for a measurement: every ket is projected on outcome 1 and on outcome 0, the branches
go on from there, and the kets of both make up the result. -/
theorem outcomes {q : Nat} {C₁ C₀ : BaseCom dim} {Ψ Ψ₁ Ψ₀ Φ₁ Φ₀ : List (Ket dim)}
    (one : Takes (proj q dim true) Ψ Ψ₁) (zero : Takes (proj q dim false) Ψ Ψ₀)
    (h₁ : {{ Ensemble Ψ₁ }} C₁ {{ Ensemble Φ₁ }}) (h₀ : {{ Ensemble Ψ₀ }} C₀ {{ Ensemble Φ₀ }}) :
    {{ Ensemble Ψ }} if measure q then C₁ else C₀ end {{ Ensemble (Φ₁ ++ Φ₀) }} :=
  meas q h₁ h₀ (by rintro ρ rfl; exact ⟨one.conj, zero.conj⟩) (by
    rintro σ₁ σ₀ rfl rfl
    simp only [Ensemble, List.map_append, List.sum_append])

end Triple

end FormalRV.QParamSpec.Hoare
