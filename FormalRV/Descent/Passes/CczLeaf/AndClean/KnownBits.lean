import FormalRV.Descent.Passes.CczLeaf.AndElim
import FormalRV.Core.PadAction.CCXToffoliComplete
import FormalRV.Core.UnitarySem.WirePermutation
import FormalRV.QPE.ControlledGates
import FormalRV.Core.Symbolic.EvalSimpEnvSet

/-!
# States with known bits

What is known of a state: wires whose bit is known, wires that agree, the operators that keep
them, and Hoare triples over that knowledge. `AndClean` defines the judgment on the source program
and proves it sound.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Core FormalRV.Core.BaseCom FormalRV.QParam.GateLang
open FormalRV.QParam
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamPPM.MeasureResetCore (SuppAt suppAt_add suppAt_proj_other)
open FormalRV.QParamSpec.Hoare
open Matrix

section Known

variable {dim : Nat}


/-! ## Known bits -/

/-- **The known bits of a state**: every wire `w` with `V w = some b` holds `b`. -/
def Bits (V : Nat → Option Bool) (ρ : DensityMat dim) : Prop :=
  ∀ w b, V w = some b → SuppAt dim w b ρ

/-- `V'` knows nothing that `V` does not. -/
def Weaker (V' V : Nat → Option Bool) : Prop := ∀ w b, V' w = some b → V w = some b

/-- `V`, with wire `w` known to hold `b`. -/
def withBit (V : Nat → Option Bool) (w : Nat) (b : Bool) : Nat → Option Bool :=
  fun x ↦ if x = w then some b else V x

/-- The wires of a list known at `|0⟩`, and nothing else. -/
def zeros (Z : List Nat) : Nat → Option Bool := fun w ↦ if w ∈ Z then some false else none

/-- Knowing the wires of `Z` at `0` is `CleanOn Z`. -/
theorem bits_zeros {Z : List Nat} {ρ : DensityMat dim} :
    Bits (zeros Z) ρ ↔ FormalRV.QParamSpecPPM.Junk.CleanOn dim Z ρ := by
  constructor
  · intro h w hw
    exact h w false (by simp [zeros, hw])
  · intro h w b hb
    by_cases hw : w ∈ Z
    · simp only [zeros, ite_eq_left hw, Option.some.injEq] at hb
      subst hb
      exact h w hw
    · simp [zeros, hw] at hb

/-- `Weaker` is reflexive. -/
theorem Weaker.refl (V : Nat → Option Bool) : Weaker V V := fun _ _ h ↦ h

/-- `Weaker` is transitive. -/
theorem Weaker.trans {V₁ V₂ V₃ : Nat → Option Bool} (h₁ : Weaker V₁ V₂) (h₂ : Weaker V₂ V₃) :
    Weaker V₁ V₃ := fun w b h ↦ h₂ w b (h₁ w b h)

/-- A state with the bits `V` has every weaker set of bits. -/
theorem Bits.weaker {V V' : Nat → Option Bool} {ρ : DensityMat dim} (h : Bits V ρ)
    (hw : Weaker V' V) : Bits V' ρ := fun w b hb ↦ h w b (hw w b hb)

/-- A wire out of range is known only in the zero state. -/
theorem suppAt_out {w : Nat} {b : Bool} {ρ : DensityMat dim} (hw : dim ≤ w)
    (h : SuppAt dim w b ρ) : ρ = 0 := by
  have hp : BaseUCom.proj w dim b = 0 := pad_u_ill_typed _ hw
  have e : BaseUCom.proj w dim b * ρ * BaseUCom.proj w dim b = ρ := h
  rw [hp, Matrix.zero_mul, Matrix.zero_mul] at e
  exact e.symm

/-! ## Operators that keep a wire's bit -/

/-- `U` keeps the computational-basis bit of wire `w`: it commutes with both projectors at `w`. -/
def Keeps (U : Square dim) (w : Nat) : Prop :=
  ∀ b, U * BaseUCom.proj w dim b = BaseUCom.proj w dim b * U

/-- Every operator keeps a wire outside the register. -/
theorem keeps_oob {U : Square dim} {w : Nat} (hw : dim ≤ w) : Keeps U w := by
  intro b
  have h0 : BaseUCom.proj w dim b = 0 := pad_u_ill_typed _ hw
  rw [h0, Matrix.mul_zero, Matrix.zero_mul]

/-- A product of two operators that keep `w` keeps `w`. -/
theorem keeps_mul {U U' : Square dim} {w : Nat} (h : Keeps U w) (h' : Keeps U' w) :
    Keeps (U * U') w := by
  intro b
  rw [Matrix.mul_assoc, h' b, ← Matrix.mul_assoc, h b, Matrix.mul_assoc]

/-- A sum of two operators that keep `w` keeps `w`. -/
theorem keeps_add {U U' : Square dim} {w : Nat} (h : Keeps U w) (h' : Keeps U' w) :
    Keeps (U + U') w := by
  intro b
  rw [Matrix.add_mul, Matrix.mul_add, h b, h' b]

/-- The zero operator keeps every wire. -/
theorem keeps_zero {w : Nat} : Keeps (0 : Square dim) w := by
  intro b
  rw [Matrix.zero_mul, Matrix.mul_zero]

/-- A unitary that does not act on `w` keeps `w`. -/
theorem keeps_of_fresh {u : BaseUCom dim} {w : Nat} (h : BaseUCom.is_fresh w u) :
    Keeps (uc_eval u) w :=
  fun b ↦ (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh w u h (BaseUCom.bool_to_matrix b)).symm

/-- A one-wire projector at any wire keeps every wire's bit. -/
theorem keeps_proj (c : Nat) (b' : Bool) (w : Nat) : Keeps (BaseUCom.proj c dim b') w :=
  fun b ↦ proj_comm_proj dim c w b' b

/-- An operator that sends each basis vector to a multiple of a basis vector with the same bit at
`w` keeps `w`'s bit. -/
theorem keeps_of_basis {U : Square dim} {w : Nat} (hw : w < dim)
    (φ : (Nat → Bool) → ℂ) (π : (Nat → Bool) → (Nat → Bool))
    (h : ∀ f, U * f_to_vec dim f = φ f • f_to_vec dim (π f)) (hπ : ∀ f, π f w = f w) :
    Keeps U w := by
  intro b
  refine FormalRV.Core.matrix_eq_of_f_to_vec _ _ (fun g ↦ ?_)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, f_to_vec_proj dim w hw b g, Matrix.mul_smul, h g,
    Matrix.mul_smul, f_to_vec_proj dim w hw b (π g), hπ g, smul_smul, smul_smul, mul_comm]

/-- `X q` keeps every wire but `q`. -/
theorem keeps_X {q w : Nat} (h : q ≠ w) : Keeps (uc_eval (BaseUCom.X q : BaseUCom dim)) w :=
  keeps_of_fresh (Ne.symm h)

/-- `H q` keeps every wire but `q`. -/
theorem keeps_H {q w : Nat} (h : q ≠ w) : Keeps (uc_eval (BaseUCom.H q : BaseUCom dim)) w :=
  keeps_of_fresh (Ne.symm h)

/-- `Rz` keeps every wire. -/
theorem keeps_Rz (θ : ℝ) (q w : Nat) : Keeps (uc_eval (BaseUCom.Rz θ q : BaseUCom dim)) w := by
  by_cases hqw : q = w
  · subst hqw
    by_cases hq : q < dim
    · exact keeps_of_basis hq _ id (f_to_vec_Rz_uc_eval dim q hq θ) (fun _ ↦ rfl)
    · exact keeps_oob (by omega)
  · exact keeps_of_fresh (Ne.symm hqw)

/-- A `CNOT` keeps every wire but its target, its control included. -/
theorem keeps_CNOT {c t w : Nat} (ht : t ≠ w) :
    Keeps (uc_eval (BaseUCom.CNOT c t : BaseUCom dim)) w := by
  show Keeps (pad_ctrl dim c t σx) w
  unfold pad_ctrl
  refine keeps_add (keeps_proj c false w) (keeps_mul (keeps_proj c true w) ?_)
  intro b
  exact pad_u_disjoint_comm' dim t w σx _ ht

/-- An operator with an out-of-range wire under one of its one-wire factors is zero. -/
theorem uc_eval_app1_oob {u : BaseUnitary 1} {n : Nat} (hn : dim ≤ n) :
    uc_eval (UCom.app1 u n : BaseUCom dim) = 0 := by
  match u with
  | BaseUnitary.R θ ϕ lam => exact pad_u_ill_typed _ hn

/-- A Toffoli on three distinct wires keeps every wire but its target. -/
theorem keeps_CCX {a b t w : Nat} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (htw : t ≠ w) :
    Keeps (uc_eval (BaseUCom.CCX a b t : BaseUCom dim)) w := by
  by_cases hw : w < dim
  · by_cases hr : a < dim ∧ b < dim ∧ t < dim
    · obtain ⟨ha, hb, hc⟩ := hr
      refine keeps_of_basis hw (fun _ ↦ 1) (fun f ↦ update f t (xor (f t) (f a && f b)))
        (fun f ↦ ?_) (fun f ↦ update_neq _ _ _ _ (Ne.symm htw))
      rw [one_smul]
      exact f_to_vec_CCX_proved dim a b t ha hb hc hab hat hbt f
    · have h0 : uc_eval (BaseUCom.CCX a b t : BaseUCom dim) = 0 := by
        rw [uc_eval_CCX_eq_left_chain]
        simp only [uc_eval_seq]
        rcases (show dim ≤ a ∨ dim ≤ b ∨ dim ≤ t by omega) with h | h | h
        · rw [show uc_eval (BaseUCom.T a : BaseUCom dim) = 0 from uc_eval_app1_oob h]
          simp only [Matrix.mul_zero, Matrix.zero_mul]
        · rw [show uc_eval (BaseUCom.T b : BaseUCom dim) = 0 from uc_eval_app1_oob h]
          simp only [Matrix.mul_zero, Matrix.zero_mul]
        · rw [show uc_eval (BaseUCom.T t : BaseUCom dim) = 0 from uc_eval_app1_oob h]
          simp only [Matrix.mul_zero, Matrix.zero_mul]
      rw [h0]
      exact keeps_zero
  · exact keeps_oob (by omega)

/-- A controlled phase on two distinct wires keeps every wire. -/
theorem keeps_cRz {c t : Nat} (hct : c ≠ t) (θ : ℝ) (w : Nat) :
    Keeps (uc_eval (BaseUCom.controlled_Rz c t θ : BaseUCom dim)) w := by
  by_cases hw : w < dim
  · by_cases hr : c < dim ∧ t < dim
    · exact keeps_of_basis hw _ id (fun f ↦
        FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim c t hr.1 hr.2 hct θ f)
        (fun _ ↦ rfl)
    · have h0 : uc_eval (BaseUCom.controlled_Rz c t θ : BaseUCom dim) = 0 := by
        simp only [BaseUCom.controlled_Rz, uc_eval_seq]
        rcases (show dim ≤ c ∨ dim ≤ t by omega) with h | h
        · rw [show uc_eval (BaseUCom.Rz (θ / 2) c : BaseUCom dim) = 0 from uc_eval_app1_oob h]
          simp only [Matrix.mul_zero]
        · rw [show uc_eval (BaseUCom.Rz (θ / 2) t : BaseUCom dim) = 0 from uc_eval_app1_oob h]
          simp only [Matrix.zero_mul]
      rw [h0]
      exact keeps_zero
  · exact keeps_oob (by omega)

/-- What an operator that keeps `w` does to a state known at `w`. -/
theorem suppAt_keeps {U : Square dim} {w : Nat} {b : Bool} {ρ : DensityMat dim} (hU : Keeps U w)
    (h : SuppAt dim w b ρ) : SuppAt dim w b (U * ρ * Uᴴ) :=
  MeasureResetCore.suppAt_conj U (hU b) h

/-! ## Two wires that agree -/

/-- The projector onto the states in which wires `t` and `a` hold the same bit. -/
noncomputable def eqProj (t a : Nat) : Square dim :=
  BaseUCom.proj t dim false * BaseUCom.proj a dim false +
    BaseUCom.proj t dim true * BaseUCom.proj a dim true

/-- **`ρ` lives where wires `t` and `a` agree.** -/
def SuppEq (t a : Nat) (ρ : DensityMat dim) : Prop := eqProj t a * ρ * eqProj t a = ρ

/-- The agreement projector of two wires is symmetric in them. -/
theorem eqProj_symm (t a : Nat) : (eqProj a t : Square dim) = eqProj t a := by
  simp only [eqProj, proj_comm_proj dim a t]

/-- The agreement projector is self-adjoint. -/
theorem eqProj_conjTranspose (t a : Nat) : (eqProj t a : Square dim)ᴴ = eqProj t a := by
  simp only [eqProj, conjTranspose_add, conjTranspose_mul, BaseUCom.proj_conjTranspose,
    proj_comm_proj dim a t]

/-- An operator that keeps both wires commutes with their agreement projector. -/
theorem keeps_eqProj {U : Square dim} {t a : Nat} (ht : Keeps U t) (ha : Keeps U a) :
    U * eqProj t a = eqProj t a * U := by
  have h : ∀ x, U * (BaseUCom.proj t dim x * BaseUCom.proj a dim x) =
      (BaseUCom.proj t dim x * BaseUCom.proj a dim x) * U := fun x ↦ by
    rw [← Matrix.mul_assoc, ht x, Matrix.mul_assoc, ha x, ← Matrix.mul_assoc]
  simp only [eqProj, Matrix.mul_add, Matrix.add_mul, h]

/-- Conjugation by an operator that commutes with the agreement projector keeps the agreement. -/
theorem suppEq_conj {U : Square dim} {t a : Nat} {ρ : DensityMat dim}
    (hU : U * eqProj t a = eqProj t a * U) (h : SuppEq t a ρ) : SuppEq t a (U * ρ * Uᴴ) := by
  have hH : Uᴴ * eqProj t a = eqProj t a * Uᴴ := by
    have e := congrArg conjTranspose hU
    simp only [conjTranspose_mul, eqProj_conjTranspose] at e
    exact e.symm
  unfold SuppEq at h ⊢
  calc eqProj t a * (U * ρ * Uᴴ) * eqProj t a
      = (eqProj t a * U) * ρ * (Uᴴ * eqProj t a) := by simp only [Matrix.mul_assoc]
    _ = U * (eqProj t a * ρ * eqProj t a) * Uᴴ := by
        rw [← hU, hH]; simp only [Matrix.mul_assoc]
    _ = U * ρ * Uᴴ := by rw [h]

/-- Conjugation by an operator that keeps both wires keeps their agreement. -/
theorem suppEq_keeps {U : Square dim} {t a : Nat} {ρ : DensityMat dim} (ht : Keeps U t)
    (ha : Keeps U a) (h : SuppEq t a ρ) : SuppEq t a (U * ρ * Uᴴ) :=
  suppEq_conj (keeps_eqProj ht ha) h

/-- Agreement is closed under sums of states. -/
theorem suppEq_add {t a : Nat} {σ τ : DensityMat dim} (h₁ : SuppEq t a σ) (h₂ : SuppEq t a τ) :
    SuppEq t a (σ + τ) := by
  unfold SuppEq at *
  rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂]

/-- The zero state has every agreement. -/
theorem suppEq_zero {t a : Nat} : SuppEq t a (0 : DensityMat dim) := by
  unfold SuppEq
  rw [Matrix.mul_zero, Matrix.zero_mul]

/-- Agreement is symmetric. -/
theorem suppEq_symm {t a : Nat} {ρ : DensityMat dim} (h : SuppEq t a ρ) : SuppEq a t ρ := by
  unfold SuppEq at *
  rw [eqProj_symm]
  exact h

/-- Two projectors at `t` and at `a`: their product against `P_t b P_a b`. -/
theorem projPair_mul (t a : Nat) (x y b : Bool) :
    (BaseUCom.proj t dim x * BaseUCom.proj a dim y) *
        (BaseUCom.proj t dim b * BaseUCom.proj a dim b) =
      if x = b ∧ y = b then BaseUCom.proj t dim b * BaseUCom.proj a dim b else 0 := by
  have e : (BaseUCom.proj t dim x * BaseUCom.proj a dim y) *
      (BaseUCom.proj t dim b * BaseUCom.proj a dim b) =
      (BaseUCom.proj t dim x * BaseUCom.proj t dim b) *
        (BaseUCom.proj a dim y * BaseUCom.proj a dim b) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (BaseUCom.proj a dim y), proj_comm_proj dim a t,
      Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [e]
  by_cases hx : x = b
  · subst hx
    by_cases hy : y = x
    · subst hy
      rw [BaseUCom.proj_mul_proj, BaseUCom.proj_mul_proj, ite_eq_left ⟨rfl, rfl⟩]
    · rw [BaseUCom.proj_mul_proj_ne a dim y x hy, Matrix.mul_zero, ite_eq_right (fun h ↦ hy h.2)]
  · rw [BaseUCom.proj_mul_proj_ne t dim x b hx, Matrix.zero_mul, ite_eq_right (fun h ↦ hx h.1)]

/-- The agreement projector fixes, on the left, the product of the two wires' projectors onto one
value. -/
theorem eqProj_mul_pair (t a : Nat) (b : Bool) :
    eqProj t a * (BaseUCom.proj t dim b * BaseUCom.proj a dim b) =
      BaseUCom.proj t dim b * BaseUCom.proj a dim b := by
  unfold eqProj
  rw [Matrix.add_mul, projPair_mul, projPair_mul]
  cases b <;> simp

/-- The agreement projector fixes, on the right, the product of the two wires' projectors onto one
value. -/
theorem pair_mul_eqProj (t a : Nat) (b : Bool) :
    (BaseUCom.proj a dim b * BaseUCom.proj t dim b) * eqProj t a =
      BaseUCom.proj a dim b * BaseUCom.proj t dim b := by
  have e := congrArg conjTranspose (eqProj_mul_pair (dim := dim) t a b)
  simp only [conjTranspose_mul, eqProj_conjTranspose, BaseUCom.proj_conjTranspose] at e
  exact e

/-- **A state known at `b` on both wires lives where they agree.** -/
theorem suppEq_of_suppAt {t a : Nat} {b : Bool} {σ : DensityMat dim} (ht : SuppAt dim t b σ)
    (ha : SuppAt dim a b σ) : SuppEq t a σ := by
  have e : σ = (BaseUCom.proj t dim b * BaseUCom.proj a dim b) * σ *
      (BaseUCom.proj a dim b * BaseUCom.proj t dim b) := by
    have ht' : BaseUCom.proj t dim b * σ * BaseUCom.proj t dim b = σ := ht
    have ha' : BaseUCom.proj a dim b * σ * BaseUCom.proj a dim b = σ := ha
    conv_lhs => rw [← ht', ← ha']
    simp only [Matrix.mul_assoc]
  unfold SuppEq
  rw [e]
  calc eqProj t a * ((BaseUCom.proj t dim b * BaseUCom.proj a dim b) * σ *
        (BaseUCom.proj a dim b * BaseUCom.proj t dim b)) * eqProj t a
      = (eqProj t a * (BaseUCom.proj t dim b * BaseUCom.proj a dim b)) * σ *
        ((BaseUCom.proj a dim b * BaseUCom.proj t dim b) * eqProj t a) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [eqProj_mul_pair, pair_mul_eqProj]

/-- **A branch on `t` of a state where `t` and `a` agree knows `a`.** -/
theorem suppAt_of_suppEq {t a : Nat} {ρ : DensityMat dim} (h : SuppEq t a ρ) (b : Bool) :
    SuppAt dim a b (BaseUCom.proj t dim b * ρ * BaseUCom.proj t dim b) := by
  have hl : BaseUCom.proj t dim b * eqProj t a =
      BaseUCom.proj t dim b * BaseUCom.proj a dim b := by
    unfold eqProj
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    cases b
    · rw [BaseUCom.proj_mul_proj, BaseUCom.proj_mul_proj_ne t dim false true (by decide),
        Matrix.zero_mul, add_zero]
    · rw [BaseUCom.proj_mul_proj, BaseUCom.proj_mul_proj_ne t dim true false (by decide),
        Matrix.zero_mul, zero_add]
  have hr : eqProj t a * BaseUCom.proj t dim b =
      BaseUCom.proj a dim b * BaseUCom.proj t dim b := by
    have e := congrArg conjTranspose hl
    simp only [conjTranspose_mul, eqProj_conjTranspose, BaseUCom.proj_conjTranspose] at e
    exact e
  have e : BaseUCom.proj t dim b * ρ * BaseUCom.proj t dim b =
      (BaseUCom.proj t dim b * BaseUCom.proj a dim b) * ρ *
        (BaseUCom.proj a dim b * BaseUCom.proj t dim b) := by
    conv_lhs => rw [← h]
    calc BaseUCom.proj t dim b * (eqProj t a * ρ * eqProj t a) * BaseUCom.proj t dim b
        = (BaseUCom.proj t dim b * eqProj t a) * ρ * (eqProj t a * BaseUCom.proj t dim b) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hl, hr]
  show BaseUCom.proj a dim b * (BaseUCom.proj t dim b * ρ * BaseUCom.proj t dim b) *
    BaseUCom.proj a dim b = BaseUCom.proj t dim b * ρ * BaseUCom.proj t dim b
  rw [e]
  have h1 : BaseUCom.proj a dim b * (BaseUCom.proj t dim b * BaseUCom.proj a dim b) =
      BaseUCom.proj t dim b * BaseUCom.proj a dim b := by
    rw [← Matrix.mul_assoc, proj_comm_proj dim a t, Matrix.mul_assoc, BaseUCom.proj_mul_proj]
  have h2 : (BaseUCom.proj a dim b * BaseUCom.proj t dim b) * BaseUCom.proj a dim b =
      BaseUCom.proj a dim b * BaseUCom.proj t dim b := by
    rw [Matrix.mul_assoc, proj_comm_proj dim t a, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj]
  calc BaseUCom.proj a dim b * ((BaseUCom.proj t dim b * BaseUCom.proj a dim b) * ρ *
        (BaseUCom.proj a dim b * BaseUCom.proj t dim b)) * BaseUCom.proj a dim b
      = (BaseUCom.proj a dim b * (BaseUCom.proj t dim b * BaseUCom.proj a dim b)) * ρ *
        ((BaseUCom.proj a dim b * BaseUCom.proj t dim b) * BaseUCom.proj a dim b) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]


/-- On a basis state the agreement projector is `1` when the two wires agree and `0` otherwise. -/
theorem eqProj_f_to_vec {t a : Nat} (ht : t < dim) (ha : a < dim) (g : Nat → Bool) :
    eqProj t a * f_to_vec dim g = (if g t = g a then (1 : ℂ) else 0) • f_to_vec dim g := by
  unfold eqProj
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, f_to_vec_proj dim a ha false g,
    f_to_vec_proj dim a ha true g, Matrix.mul_smul, Matrix.mul_smul,
    f_to_vec_proj dim t ht false g, f_to_vec_proj dim t ht true g, smul_smul, smul_smul,
    ← add_smul]
  cases g t <;> cases g a <;> simp

/-- A `CNOT` from `a` onto a `|0⟩` target makes the target agree with `a`. -/
theorem eqProj_CNOT_proj {t a : Nat} (ht : t < dim) (ha : a < dim) (hta : t ≠ a) :
    eqProj t a * uc_eval (BaseUCom.CNOT a t : BaseUCom dim) * BaseUCom.proj t dim false =
      uc_eval (BaseUCom.CNOT a t : BaseUCom dim) * BaseUCom.proj t dim false := by
  refine FormalRV.Core.matrix_eq_of_f_to_vec _ _ (fun g ↦ ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_proj dim t ht false g, Matrix.mul_smul, Matrix.mul_smul,
    f_to_vec_CNOT_proved dim a t g ha ht (Ne.symm hta), eqProj_f_to_vec ht ha, smul_smul]
  cases hg : g t
  · simp [update_neq _ _ _ _ (Ne.symm hta)]
  · simp

/-- A `CNOT` from `a` onto a target that agrees with `a` returns the target to `|0⟩`. -/
theorem proj_CNOT_eqProj {t a : Nat} (ht : t < dim) (ha : a < dim) (hta : t ≠ a) :
    BaseUCom.proj t dim false * uc_eval (BaseUCom.CNOT a t : BaseUCom dim) * eqProj t a =
      uc_eval (BaseUCom.CNOT a t : BaseUCom dim) * eqProj t a := by
  refine FormalRV.Core.matrix_eq_of_f_to_vec _ _ (fun g ↦ ?_)
  simp only [Matrix.mul_assoc]
  rw [eqProj_f_to_vec ht ha, Matrix.mul_smul, Matrix.mul_smul,
    f_to_vec_CNOT_proved dim a t g ha ht (Ne.symm hta), f_to_vec_proj dim t ht false, smul_smul]
  by_cases hg : g t = g a
  · simp [hg]
  · simp [hg]

/-- A `CNOT` whose control is out of range is zero. -/
theorem uc_eval_CNOT_oob {a t : Nat} (ha : dim ≤ a) :
    uc_eval (BaseUCom.CNOT a t : BaseUCom dim) = 0 := by
  show pad_ctrl dim a t σx = 0
  unfold pad_ctrl
  rw [pad_u_ill_typed _ ha, pad_u_ill_typed _ ha, Matrix.zero_mul, add_zero]

/-- The agreement projector of a wire outside the register is `0`. -/
theorem eqProj_oob {t a : Nat} (h : dim ≤ t ∨ dim ≤ a) : (eqProj t a : Square dim) = 0 := by
  unfold eqProj
  rcases h with h | h
  · rw [show BaseUCom.proj t dim false = 0 from pad_u_ill_typed _ h,
      show BaseUCom.proj t dim true = 0 from pad_u_ill_typed _ h]
    simp
  · rw [show BaseUCom.proj a dim false = 0 from pad_u_ill_typed _ h,
      show BaseUCom.proj a dim true = 0 from pad_u_ill_typed _ h]
    simp

/-- **Copying a wire onto a `|0⟩` target**: after `CNOT a t`, the two wires agree. -/
theorem suppEq_CNOT {t a : Nat} (hta : t ≠ a) {ρ : DensityMat dim}
    (h : SuppAt dim t false ρ) :
    SuppEq t a (uc_eval (BaseUCom.CNOT a t : BaseUCom dim) * ρ *
      (uc_eval (BaseUCom.CNOT a t : BaseUCom dim))ᴴ) := by
  by_cases ht : t < dim
  · by_cases ha : a < dim
    · have hP : (BaseUCom.proj t dim false)ᴴ = BaseUCom.proj t dim false :=
        BaseUCom.proj_conjTranspose t dim false
      have hρ : BaseUCom.proj t dim false * ρ * BaseUCom.proj t dim false = ρ := h
      set U := uc_eval (BaseUCom.CNOT a t : BaseUCom dim)
      set P := BaseUCom.proj t dim false
      have e : U * ρ * Uᴴ = (U * P) * ρ * (U * P)ᴴ := by
        rw [conjTranspose_mul, hP]
        conv_lhs => rw [← hρ]
        simp only [Matrix.mul_assoc]
      unfold SuppEq
      rw [e]
      have key := eqProj_CNOT_proj (dim := dim) ht ha hta
      have key' : (U * P)ᴴ * eqProj t a = (U * P)ᴴ := by
        have k2 := congrArg conjTranspose key
        simp only [conjTranspose_mul, eqProj_conjTranspose] at k2
        rw [conjTranspose_mul]
        simpa only [Matrix.mul_assoc] using k2
      calc eqProj t a * ((U * P) * ρ * (U * P)ᴴ) * eqProj t a
          = (eqProj t a * U * P) * ρ * ((U * P)ᴴ * eqProj t a) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [key, key']
    · rw [uc_eval_CNOT_oob (by omega)]
      simp only [Matrix.zero_mul, conjTranspose_zero, Matrix.mul_zero]
      exact suppEq_zero
  · rw [suppAt_out (by omega) h]
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    exact suppEq_zero

/-- **Uncopying**: after `CNOT a t` on a state where `t` agrees with `a`, `t` is at `|0⟩`. -/
theorem suppAt_CNOT_of_suppEq {t a : Nat} (hta : t ≠ a) {ρ : DensityMat dim}
    (h : SuppEq t a ρ) :
    SuppAt dim t false (uc_eval (BaseUCom.CNOT a t : BaseUCom dim) * ρ *
      (uc_eval (BaseUCom.CNOT a t : BaseUCom dim))ᴴ) := by
  by_cases hr : t < dim ∧ a < dim
  · set U := uc_eval (BaseUCom.CNOT a t : BaseUCom dim)
    set P := BaseUCom.proj t dim false
    have hP : Pᴴ = P := BaseUCom.proj_conjTranspose t dim false
    have e : U * ρ * Uᴴ = (U * eqProj t a) * ρ * (U * eqProj t a)ᴴ := by
      rw [conjTranspose_mul, eqProj_conjTranspose]
      conv_lhs => rw [← h]
      simp only [Matrix.mul_assoc]
    have key := proj_CNOT_eqProj (dim := dim) hr.1 hr.2 hta
    have key' : (U * eqProj t a)ᴴ * P = (U * eqProj t a)ᴴ := by
      have k2 := congrArg conjTranspose key
      simp only [conjTranspose_mul, eqProj_conjTranspose, BaseUCom.proj_conjTranspose] at k2
      rw [conjTranspose_mul, eqProj_conjTranspose]
      simpa only [Matrix.mul_assoc] using k2
    show P * (U * ρ * Uᴴ) * P = U * ρ * Uᴴ
    rw [e]
    calc P * ((U * eqProj t a) * ρ * (U * eqProj t a)ᴴ) * P
        = (P * U * eqProj t a) * ρ * ((U * eqProj t a)ᴴ * P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [key, key']
  · have h0 : ρ = 0 := by
      rw [← h, eqProj_oob (by omega)]
      simp
    rw [h0]
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    exact MeasureResetCore.suppAt_zero

/-- **A measurement into a record at `|0⟩` makes the record agree with the measured wire.** -/
theorem suppEq_measure {q k : Nat} (hqk : q ≠ k) {ρ : DensityMat dim}
    (h : SuppAt dim k false ρ) :
    SuppEq k q (c_eval (Com.meas q (Com.embedU (BaseUCom.X k)) Com.cskip : BaseCom dim) ρ) := by
  by_cases hk : k < dim
  · rw [c_eval_meas, c_eval_skip, BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
    refine suppEq_add (suppEq_of_suppAt (b := true) ?_ ?_) (suppEq_of_suppAt (b := false) ?_ ?_)
    · show SuppAt dim k true (uc_eval (BaseUCom.X k) * _ * (uc_eval (BaseUCom.X k))ᴴ)
      rw [uc_eval_X_eq, LadderConjugation.padX_conjTranspose]
      refine MeasureResetCore.suppAt_flip_ft hk ?_
      have := suppAt_keeps (keeps_proj q true k) h
      rwa [BaseUCom.proj_conjTranspose] at this
    · show SuppAt dim q true (uc_eval (BaseUCom.X k) * _ * (uc_eval (BaseUCom.X k))ᴴ)
      exact suppAt_keeps (keeps_X (Ne.symm hqk)) (MeasureResetCore.suppAt_of_proj dim q true ρ)
    · have := suppAt_keeps (keeps_proj q false k) h
      rwa [BaseUCom.proj_conjTranspose] at this
    · exact MeasureResetCore.suppAt_of_proj dim q false ρ
  · rw [suppAt_out (by omega) h, c_eval_zero]
    exact suppEq_zero

/-! ## What is known of a state -/

/-- **Known bits and known agreements**: `bits w = some b`, wire `w` holds `b`; `pars t = some a`,
wires `t` and `a` hold the same bit. -/
structure Know where
  bits : Nat → Option Bool
  pars : Nat → Option Nat

/-- The state has the known bits and the known agreements of `K`. -/
def Know.Holds (K : Know) (ρ : DensityMat dim) : Prop :=
  Bits K.bits ρ ∧ ∀ t a, K.pars t = some a → SuppEq t a ρ

/-- `K'` knows nothing that `K` does not. -/
def Know.Le (K' K : Know) : Prop :=
  Weaker K'.bits K.bits ∧ ∀ t a, K'.pars t = some a → K.pars t = some a

/-- `Know.Le` is reflexive. -/
theorem Know.Le.refl (K : Know) : K.Le K := ⟨Weaker.refl _, fun _ _ h ↦ h⟩

/-- `Know.Le` is transitive. -/
theorem Know.Le.trans {K₁ K₂ K₃ : Know} (h₁ : K₁.Le K₂) (h₂ : K₂.Le K₃) : K₁.Le K₃ :=
  ⟨h₁.1.trans h₂.1, fun t a h ↦ h₂.2 t a (h₁.2 t a h)⟩

/-- A state that meets `K` meets every weaker `K'`. -/
theorem Know.Holds.mono {K K' : Know} {ρ : DensityMat dim} (h : K.Holds ρ) (hle : K'.Le K) :
    K'.Holds ρ :=
  ⟨h.1.weaker hle.1, fun t a ht ↦ h.2 t a (hle.2 t a ht)⟩

/-- The zero state meets every knowledge. -/
theorem Know.holds_zero (K : Know) : K.Holds (0 : DensityMat dim) :=
  ⟨fun _ _ _ ↦ MeasureResetCore.suppAt_zero, fun _ _ _ ↦ suppEq_zero⟩

/-- Knowledge is closed under sums of states. -/
theorem Know.Holds.add {K : Know} {σ τ : DensityMat dim} (h₁ : K.Holds σ) (h₂ : K.Holds τ) :
    K.Holds (σ + τ) :=
  ⟨fun w b hw ↦ suppAt_add (h₁.1 w b hw) (h₂.1 w b hw),
    fun t a ht ↦ suppEq_add (h₁.2 t a ht) (h₂.2 t a ht)⟩

/-- An operator that keeps every wire `K'` speaks of. -/
theorem Know.Holds.conj {K K' : Know} {U : Square dim} {ρ : DensityMat dim} (h : K.Holds ρ)
    (hb : ∀ w c, K'.bits w = some c → Keeps U w ∧ K.bits w = some c)
    (hp : ∀ x y, K'.pars x = some y → Keeps U x ∧ Keeps U y ∧ K.pars x = some y) :
    K'.Holds (U * ρ * Uᴴ) :=
  ⟨fun w c hw ↦ suppAt_keeps (hb w c hw).1 (h.1 w c (hb w c hw).2),
    fun x y hx ↦ suppEq_keeps (hp x y hx).1 (hp x y hx).2.1 (h.2 x y (hp x y hx).2.2)⟩

/-- **A branch on wire `n`**: `n` holds `b`, and so does every wire known to agree with `n`. -/
def Know.branch (K : Know) (n : Nat) (b : Bool) : Know :=
  ⟨fun w ↦ if w = n then some b else if K.pars w = some n then some b
    else if K.pars n = some w then some b else K.bits w, K.pars⟩

/-- A branch of a measurement of `n` meets `K` with `n` known at the branch's value. -/
theorem Know.Holds.branch {K : Know} {ρ : DensityMat dim} (h : K.Holds ρ) (n : Nat) (b : Bool) :
    (K.branch n b).Holds (BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ) := by
  rw [BaseUCom.proj_conjTranspose]
  refine ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
  · simp only [Know.branch] at hw
    split_ifs at hw with h1 h2 h3
    · cases hw; subst h1; exact MeasureResetCore.suppAt_of_proj _ _ _ _
    · cases hw; exact suppAt_of_suppEq (suppEq_symm (h.2 w n h2)) _
    · cases hw; exact suppAt_of_suppEq (h.2 n w h3) _
    · have := suppAt_keeps (keeps_proj n b w) (h.1 w c hw)
      rwa [BaseUCom.proj_conjTranspose] at this
  · have := suppEq_keeps (keeps_proj n b x) (keeps_proj n b y) (h.2 x y hx)
    rwa [BaseUCom.proj_conjTranspose] at this

/-! ## Triples over what is known -/

/-- **A known-facts triple**: on every state with the facts `K`, the Toffoli targets of `C` are
clean, and `C` takes the state to one with the facts `K'`. -/
def KTriple (K : Know) (C : BaseCom dim) (K' : Know) : Prop :=
  CcxClean K.Holds C ∧ Triple K.Holds C K'.Holds

/-- A command with a knowledge triple from `K` has clean Toffoli targets on every set of inputs that
meet `K`. -/
theorem KTriple.ccxClean {K K' : Know} {C : BaseCom dim} (h : KTriple K C K')
    {S : DensityMat dim → Prop} (hS : ∀ ρ, S ρ → K.Holds ρ) : CcxClean S C :=
  CcxClean.mono C h.1 hS

/-- `skip` takes a knowledge to every weaker one. -/
theorem KTriple.skip {K K' : Know} (h : K'.Le K) : KTriple K (Com.cskip : BaseCom dim) K' :=
  ⟨trivial, fun _ hρ ↦ by simpa only [c_eval_skip] using hρ.mono h⟩

/-- Knowledge triples compose in sequence. -/
theorem KTriple.useq {K K₁ K₂ : Know} {A B : BaseCom dim} (hA : KTriple K A K₁)
    (hB : KTriple K₁ B K₂) : KTriple K (Com.useq A B) K₂ :=
  ⟨⟨hA.1, CcxClean.mono B hB.1 (fun _ ⟨ρ, hρ, e⟩ ↦ e ▸ hA.2 ρ hρ)⟩,
    fun ρ hρ ↦ by simpa only [c_eval_useq] using hB.2 _ (hA.2 ρ hρ)⟩

/-- A knowledge triple holds from a stronger start to a weaker end. -/
theorem KTriple.weaken {K K₀ K' K₁ : Know} {C : BaseCom dim} (h : KTriple K C K')
    (h₀ : K.Le K₀) (h₁ : K₁.Le K') : KTriple K₀ C K₁ :=
  ⟨h.ccxClean (fun _ hρ ↦ hρ.mono h₀), fun ρ hρ ↦ (h.2 ρ (hρ.mono h₀)).mono h₁⟩

/-- A sequence is judged the same way whichever way it is grouped. -/
theorem KTriple.assoc {K K' : Know} {A B C : BaseCom dim}
    (h : KTriple K (Com.useq (Com.useq A B) C) K') : KTriple K (Com.useq A (Com.useq B C)) K' := by
  obtain ⟨⟨⟨hA, hB⟩, hC⟩, ht⟩ := h
  refine ⟨⟨hA, hB, CcxClean.mono C hC ?_⟩, fun ρ hρ ↦ ?_⟩
  · rintro _ ⟨σ, ⟨ρ, hρ, rfl⟩, rfl⟩
    exact ⟨ρ, hρ, by simp only [c_eval_useq]⟩
  · simpa only [c_eval_useq] using ht ρ hρ

/-- **A unitary leaf**: a Toffoli finds its target known at `0`, and every fact kept is on wires
the leaf keeps. -/
theorem KTriple.unitary {K K' : Know} {u : BaseUCom dim}
    (hcc : ∀ a b t, u = BaseUCom.CCX a b t → K.bits t = some false)
    (hb : ∀ w c, K'.bits w = some c → Keeps (uc_eval u) w ∧ K.bits w = some c)
    (hp : ∀ x y, K'.pars x = some y →
      Keeps (uc_eval u) x ∧ Keeps (uc_eval u) y ∧ K.pars x = some y) :
    KTriple K (Com.embedU u) K' :=
  ⟨fun a b t hu _ hρ ↦ hρ.1 t false (hcc a b t hu), fun _ hρ ↦ hρ.conj hb hp⟩

/-- `X q` flips the bit of `q`; facts on other wires are kept. -/
theorem KTriple.x {K K' : Know} {q : Nat}
    (hb : ∀ w c, K'.bits w = some c →
      (w = q ∧ K.bits q = some (!c)) ∨ (w ≠ q ∧ K.bits w = some c))
    (hp : ∀ x y, K'.pars x = some y → x ≠ q ∧ y ≠ q ∧ K.pars x = some y) :
    KTriple K (Com.embedU (BaseUCom.X q) : BaseCom dim) K' := by
  refine ⟨fun a b t hu ↦ absurd hu (X_ne_CCX q a b t),
    fun ρ hρ ↦ ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩⟩
  · rcases hb w c hw with ⟨rfl, hv⟩ | ⟨hne, hv⟩
    · show SuppAt dim w c (uc_eval (BaseUCom.X w) * ρ * (uc_eval (BaseUCom.X w))ᴴ)
      by_cases hw' : w < dim
      · have h := MeasureResetCore.suppAt_flip hw' (hρ.1 w (!c) hv)
        rw [Bool.not_not] at h
        rw [uc_eval_X_eq, LadderConjugation.padX_conjTranspose]
        exact h
      · rw [suppAt_out (by omega) (hρ.1 w (!c) hv)]
        simp only [Matrix.mul_zero, Matrix.zero_mul]
        exact MeasureResetCore.suppAt_zero
    · exact suppAt_keeps (keeps_X (Ne.symm hne)) (hρ.1 w c hv)
  · obtain ⟨h1, h2, h3⟩ := hp x y hx
    exact suppEq_keeps (keeps_X (Ne.symm h1)) (keeps_X (Ne.symm h2)) (hρ.2 x y h3)

/-- **A `CNOT c t`**: a wire other than `t` keeps its bit; `t` becomes `0` if it was known to agree
with `c`, and becomes known to agree with `c` if it was `0`. -/
theorem KTriple.cnot {K K' : Know} {c t : Nat}
    (hb : ∀ w b, K'.bits w = some b →
      (w = t ∧ b = false ∧ c ≠ t ∧ K.pars w = some c) ∨ (w ≠ t ∧ K.bits w = some b))
    (hp : ∀ x y, K'.pars x = some y →
      (x = t ∧ y = c ∧ y ≠ x ∧ K.bits x = some false) ∨ (x ≠ t ∧ y ≠ t ∧ K.pars x = some y)) :
    KTriple K (Com.embedU (BaseUCom.CNOT c t) : BaseCom dim) K' := by
  refine ⟨fun a b t' hu ↦ absurd hu (CNOT_ne_CCX c t a b t'),
    fun ρ hρ ↦ ⟨fun w b hw ↦ ?_, fun x y hx ↦ ?_⟩⟩
  · rcases hb w b hw with ⟨rfl, rfl, hct, hv⟩ | ⟨hne, hv⟩
    · exact suppAt_CNOT_of_suppEq (Ne.symm hct) (hρ.2 w c hv)
    · exact suppAt_keeps (keeps_CNOT (Ne.symm hne)) (hρ.1 w b hv)
  · rcases hp x y hx with ⟨rfl, rfl, hct, hv⟩ | ⟨h1, h2, hv⟩
    · exact suppEq_CNOT (Ne.symm hct) (hρ.1 x false hv)
    · exact suppEq_keeps (keeps_CNOT (Ne.symm h1)) (keeps_CNOT (Ne.symm h2)) (hρ.2 x y hv)

/-- **A measurement of `q` into the record `k`**: facts away from `k` are kept, and a record known
at `0` becomes known to agree with `q`. -/
theorem KTriple.measure {K K' : Know} {q k : Nat}
    (hb : ∀ w c, K'.bits w = some c → w ≠ k ∧ K.bits w = some c)
    (hp : ∀ x y, K'.pars x = some y →
      (x = k ∧ y = q ∧ y ≠ x ∧ K.bits x = some false) ∨ (x ≠ k ∧ y ≠ k ∧ K.pars x = some y)) :
    KTriple K (Com.meas q (Com.embedU (BaseUCom.X k)) Com.cskip : BaseCom dim) K' := by
  refine ⟨⟨fun a b t hu ↦ absurd hu (X_ne_CCX k a b t), trivial⟩, fun ρ hρ ↦ ?_⟩
  have hsplit : c_eval (Com.meas q (Com.embedU (BaseUCom.X k)) Com.cskip : BaseCom dim) ρ =
      uc_eval (BaseUCom.X k) * (BaseUCom.proj q dim true * ρ * (BaseUCom.proj q dim true)ᴴ) *
        (uc_eval (BaseUCom.X k))ᴴ +
      BaseUCom.proj q dim false * ρ * (BaseUCom.proj q dim false)ᴴ := by
    rw [c_eval_meas, c_eval_skip]; rfl
  refine ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
  · obtain ⟨hwk, hv⟩ := hb w c hw
    rw [hsplit]
    exact suppAt_add (suppAt_keeps (keeps_X (Ne.symm hwk))
      (suppAt_keeps (keeps_proj q true w) (hρ.1 w c hv)))
      (suppAt_keeps (keeps_proj q false w) (hρ.1 w c hv))
  · rcases hp x y hx with ⟨rfl, rfl, hqk, hv⟩ | ⟨h1, h2, hv⟩
    · exact suppEq_measure hqk (hρ.1 x false hv)
    · rw [hsplit]
      exact suppEq_add (suppEq_keeps (keeps_X (Ne.symm h1)) (keeps_X (Ne.symm h2))
        (suppEq_keeps (keeps_proj q true x) (keeps_proj q true y) (hρ.2 x y hv)))
        (suppEq_keeps (keeps_proj q false x) (keeps_proj q false y) (hρ.2 x y hv))

/-- **A classical branch on `n`**: each branch starts from what is known with `n` fixed; the end
knows what both branches know. -/
theorem KTriple.meas {K K₁ K₂ K' : Know} {n : Nat} {A B : BaseCom dim}
    (hA : KTriple (K.branch n true) A K₁) (hB : KTriple (K.branch n false) B K₂)
    (h₁ : K'.Le K₁) (h₂ : K'.Le K₂) : KTriple K (Com.meas n A B) K' :=
  ⟨⟨CcxClean.mono A hA.1 (fun _ ⟨ρ, hρ, e⟩ ↦ e ▸ hρ.branch n true),
    CcxClean.mono B hB.1 (fun _ ⟨ρ, hρ, e⟩ ↦ e ▸ hρ.branch n false)⟩,
    fun ρ hρ ↦ by
      rw [c_eval_meas]
      exact ((hA.2 _ (hρ.branch n true)).mono h₁).add ((hB.2 _ (hρ.branch n false)).mono h₂)⟩

/-- **A classical branch on `n`, judged without the branch's bit**: a projector keeps every fact,
so each branch may start from `K` itself. -/
theorem KTriple.meas_keep {K K₁ K₂ K' : Know} {n : Nat} {A B : BaseCom dim}
    (hA : KTriple K A K₁) (hB : KTriple K B K₂) (h₁ : K'.Le K₁) (h₂ : K'.Le K₂) :
    KTriple K (Com.meas n A B) K' := by
  have hpr : ∀ (b : Bool) (ρ : DensityMat dim), K.Holds ρ →
      K.Holds (BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b)ᴴ) := fun b ρ hρ ↦
    hρ.conj (fun w c hw ↦ ⟨keeps_proj n b w, hw⟩)
      (fun x y hx ↦ ⟨keeps_proj n b x, keeps_proj n b y, hx⟩)
  exact ⟨⟨CcxClean.mono A hA.1 (fun _ ⟨ρ, hρ, e⟩ ↦ e ▸ hpr true ρ hρ),
    CcxClean.mono B hB.1 (fun _ ⟨ρ, hρ, e⟩ ↦ e ▸ hpr false ρ hρ)⟩,
    fun ρ hρ ↦ by
      rw [c_eval_meas]
      exact ((hA.2 _ (hpr true ρ hρ)).mono h₁).add ((hB.2 _ (hpr false ρ hρ)).mono h₂)⟩

/-- The ascending fold of a loop, along a chain of facts indexed by the trip. -/
theorem KTriple.foldl (X : Nat → BaseCom dim) (I : Nat → Know) :
    ∀ (n : Nat), (∀ k < n, KTriple (I k) (X k) (I (k + 1))) →
      KTriple (I 0) ((List.range n).foldl (fun acc k ↦ Com.useq acc (X k)) Com.cskip) (I n)
  | 0, _ => KTriple.skip (Know.Le.refl _)
  | n + 1, h => by
      rw [List.range_succ, List.foldl_append]
      exact (KTriple.foldl X I n (fun k hk ↦ h k (by omega))).useq (h n (by omega))

/-- The head-first fold of a loop, along a chain of facts indexed by the trip. -/
theorem KTriple.foldr (X : Nat → BaseCom dim) (I : Nat → Know) :
    ∀ (s m : Nat), (∀ k, s ≤ k → k < s + m → KTriple (I k) (X k) (I (k + 1))) →
      KTriple (I s) ((List.range' s m).foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
        (I (s + m))
  | s, 0, _ => KTriple.skip (by simpa using Know.Le.refl (I s))
  | s, m + 1, h => by
      rw [List.range'_succ, List.foldr_cons]
      have := KTriple.foldr X I (s + 1) m (fun k hk1 hk2 ↦ h k (by omega) (by omega))
      rw [show s + 1 + m = s + (m + 1) by omega] at this
      exact (h s le_rfl (by omega)).useq this

/-- The descending fold of a loop: the trip `k` runs from the facts `I (k + 1)` to `I k`. -/
theorem KTriple.foldlRev (X : Nat → BaseCom dim) (I : Nat → Know) :
    ∀ (n : Nat), (∀ k < n, KTriple (I (k + 1)) (X k) (I k)) →
      KTriple (I n) ((List.range n).reverse.foldl (fun acc k ↦ Com.useq acc (X k)) Com.cskip)
        (I 0) := by
  have gen : ∀ (ks : List Nat) (K : Know) (S : BaseCom dim) (J : Nat → Know),
      KTriple K S (J 0) → (∀ i < ks.length, KTriple (J i) (X (ks.getD i 0)) (J (i + 1))) →
        KTriple K (ks.foldl (fun acc k ↦ Com.useq acc (X k)) S) (J ks.length) := by
    intro ks
    induction ks with
    | nil => intro K S J h _; exact h
    | cons k ks ih =>
      intro K S J h hk
      exact ih K _ (fun i ↦ J (i + 1)) (h.useq (hk 0 (by simp)))
        (fun i hi ↦ hk (i + 1) (by simp only [List.length_cons]; omega))
  intro n h
  have := gen (List.range n).reverse (I n) Com.cskip (fun i ↦ I (n - i))
    (KTriple.skip (by simpa using Know.Le.refl (I n))) (fun i hi ↦ by
      simp only [List.length_reverse, List.length_range] at hi
      have hg : (List.range n).reverse.getD i 0 = n - 1 - i := by
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_reverse, List.length_range]; omega),
          List.getElem_reverse, List.getElem_range]
        simp only [List.length_range]
      rw [hg]
      show KTriple (I (n - i)) (X (n - 1 - i)) (I (n - (i + 1)))
      rw [show n - (i + 1) = n - 1 - i by omega, show n - i = n - 1 - i + 1 by omega]
      exact h (n - 1 - i) (by omega))
  simpa using this


end Known

end FormalRV.Descent.Passes
