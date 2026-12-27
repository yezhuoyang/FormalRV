import FormalRV.Descent.Passes.CczLeaf.AndElim
import FormalRV.Core.PadAction.CCXToffoliComplete
import FormalRV.Core.UnitarySem.WirePermutation
import FormalRV.QPE.ControlledGates
import FormalRV.Core.Symbolic.EvalSimpEnvSet

/-!
# The clean-target premise on the source: known bits and known agreements

`CcxClean` (`AndElim`) asks that every Toffoli of a source execution find its target at `|0⟩`.  This
module establishes it on a source program by tracking what is known of the state.

* `Know`: known bits (`bits w = some b`, wire `w` holds `b`) and known agreements (`pars t = some a`,
  wires `t` and `a` hold the same bit, `SuppEq`: the state lives in the range of `eqProj t a`).
  Agreements are what a correlation restores: `CNOT a t` onto a `|0⟩` target makes `t` agree with
  `a` (`suppEq_CNOT`), and the same `CNOT` later returns `t` to `|0⟩` (`suppAt_CNOT_of_suppEq`); a
  measurement into a record at `|0⟩` makes the record agree with the measured wire
  (`suppEq_measure`), so a branch on the record knows the wire (`Know.branch`).
* `Keeps U w`: `U` commutes with the projectors at `w`.  A `CNOT` and a Toffoli keep every wire but
  their target (`keeps_CNOT`, `keeps_CCX`, by their action on basis vectors), a phase keeps every
  wire (`keeps_Rz`, `keeps_cRz`), a projector keeps every wire (`keeps_proj`).
* `KTriple K C K'`: on every state with the facts `K`, the Toffoli targets of `C` are clean and `C`
  ends in a state with the facts `K'`; its rules are the leaves (`unitary`, `x`, `cnot`,
  `measure`), the branch `meas`, sequencing, weakening and the folds of loops.
* `CleanJ gs ae dim env off K c K'`: the judgment on the source syntax at a parameter point, with
  sets of wires given by predicates with symbolic bounds.  `CleanJ.sound`: every execution of a
  judged source is a `KTriple`, so its Toffoli targets are clean on every set of inputs with the
  start facts (`CleanJ.ccxClean`), the premise `andRef_elim` and `endpoint_spec_and` ask for.

`Know.forget`, `Know.zeroOn` and the derived rules (`CleanJ.mreset`, `CleanJ.mx`, `CleanJ.hmx`,
`CleanJ.hmrz`, `CleanJ.CX_forget`, `CleanJ.H_forget`, `CleanJ.X_forget`, the loop rules) are the
vocabulary of gadget contracts.  `Know.coarse T Z R K` (every wire below `T` and every record of `R`
forgotten, the lanes `Z` at `0`) and `Agree` (a state agrees with its start from `T` on, outside
`R`) let the contracts above a library compose (`Know.coarse_step`, `Know.coarse_le_of`).
`Audit/AliceBob/Semantic/Clean` states and proves the contracts of `AliceBob.prog`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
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
  refine FormalRV.Framework.matrix_eq_of_f_to_vec _ _ (fun g ↦ ?_)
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
  refine FormalRV.Framework.matrix_eq_of_f_to_vec _ _ (fun g ↦ ?_)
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
  refine FormalRV.Framework.matrix_eq_of_f_to_vec _ _ (fun g ↦ ?_)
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
        simpa only [Matrix.mul_assoc] using! k2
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
      simpa only [Matrix.mul_assoc] using! k2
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
  ⟨trivial, fun _ hρ ↦ by simpa only [c_eval_skip] using! hρ.mono h⟩

/-- Knowledge triples compose in sequence. -/
theorem KTriple.useq {K K₁ K₂ : Know} {A B : BaseCom dim} (hA : KTriple K A K₁)
    (hB : KTriple K₁ B K₂) : KTriple K (Com.useq A B) K₂ :=
  ⟨⟨hA.1, CcxClean.mono B hB.1 (fun _ ⟨ρ, hρ, e⟩ ↦ e ▸ hA.2 ρ hρ)⟩,
    fun ρ hρ ↦ by simpa only [c_eval_useq] using! hB.2 _ (hA.2 ρ hρ)⟩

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
  · simpa only [c_eval_useq] using! ht ρ hρ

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
  refine ⟨fun a b t hu ↦ absurd hu (X_ne_CCX q a b t), fun ρ hρ ↦ ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩⟩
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
  | s, 0, _ => KTriple.skip (by simpa using! Know.Le.refl (I s))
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
    (KTriple.skip (by simpa using! Know.Le.refl (I n))) (fun i hi ↦ by
      simp only [List.length_reverse, List.length_range] at hi
      have hg : (List.range n).reverse.getD i 0 = n - 1 - i := by
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_reverse, List.length_range]; omega),
          List.getElem_reverse, List.getElem_range]
        simp only [List.length_range]
      rw [hg]
      show KTriple (I (n - i)) (X (n - 1 - i)) (I (n - (i + 1)))
      rw [show n - (i + 1) = n - 1 - i by omega, show n - i = n - 1 - i + 1 by omega]
      exact h (n - 1 - i) (by omega))
  simpa using! this


end Known

/-! ## The judgment on the source -/

/-- **The clean-target judgment on the source**: at the parameter point `env` and offset `off`,
started on a state with the facts `K`, every Toffoli of `c` finds its target known at `0`, and the
state at the end has the facts `K'`.  Wires are absolute (the offset added); records are absolute. -/
inductive CleanJ (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat) :
    VarEnv → Nat → Know → Circ → Know → Prop
  | skip {env : VarEnv} {off : Nat} {K K' : Know} :
      K'.Le K → CleanJ gs ae dim env off K .skip K'
  | X {env : VarEnv} {off : Nat} {K K' : Know} {q : GExpr} :
      (∀ w c, K'.bits w = some c → (w = off + q.eval env ae ∧ K.bits w = some (!c)) ∨
        (w ≠ off + q.eval env ae ∧ K.bits w = some c)) →
      (∀ x y, K'.pars x = some y → x ≠ off + q.eval env ae ∧ y ≠ off + q.eval env ae ∧
        K.pars x = some y) →
      CleanJ gs ae dim env off K (.X q) K'
  | CX {env : VarEnv} {off : Nat} {K K' : Know} {a t : GExpr} :
      (∀ w b, K'.bits w = some b →
        (w = off + t.eval env ae ∧ b = false ∧ off + a.eval env ae ≠ off + t.eval env ae ∧
          K.pars w = some (off + a.eval env ae)) ∨
        (w ≠ off + t.eval env ae ∧ K.bits w = some b)) →
      (∀ x y, K'.pars x = some y →
        (x = off + t.eval env ae ∧ y = off + a.eval env ae ∧ y ≠ x ∧ K.bits x = some false) ∨
        (x ≠ off + t.eval env ae ∧ y ≠ off + t.eval env ae ∧ K.pars x = some y)) →
      CleanJ gs ae dim env off K (.CX a t) K'
  | CCX {env : VarEnv} {off : Nat} {K K' : Know} {a b t : GExpr} :
      off + a.eval env ae ≠ off + b.eval env ae → off + a.eval env ae ≠ off + t.eval env ae →
      off + b.eval env ae ≠ off + t.eval env ae →
      K.bits (off + t.eval env ae) = some false →
      (∀ w c, K'.bits w = some c → w ≠ off + t.eval env ae ∧ K.bits w = some c) →
      (∀ x y, K'.pars x = some y → x ≠ off + t.eval env ae ∧ y ≠ off + t.eval env ae ∧
        K.pars x = some y) →
      CleanJ gs ae dim env off K (.CCX a b t) K'
  | H {env : VarEnv} {off : Nat} {K K' : Know} {q : GExpr} :
      (∀ w c, K'.bits w = some c → w ≠ off + q.eval env ae ∧ K.bits w = some c) →
      (∀ x y, K'.pars x = some y → x ≠ off + q.eval env ae ∧ y ≠ off + q.eval env ae ∧
        K.pars x = some y) →
      CleanJ gs ae dim env off K (.H q) K'
  | Rz {env : VarEnv} {off : Nat} {K K' : Know} {q k : GExpr} :
      K'.Le K → CleanJ gs ae dim env off K (.Rz q k) K'
  | cRz {env : VarEnv} {off : Nat} {K K' : Know} {a t k : GExpr} :
      off + a.eval env ae ≠ off + t.eval env ae → K'.Le K →
      CleanJ gs ae dim env off K (.ctrl a (.Rz t k)) K'
  | measure {env : VarEnv} {off : Nat} {K K' : Know} {q k : GExpr} :
      (∀ w c, K'.bits w = some c → w ≠ k.eval env ae ∧ K.bits w = some c) →
      (∀ x y, K'.pars x = some y →
        (x = k.eval env ae ∧ y = off + q.eval env ae ∧ y ≠ x ∧ K.bits x = some false) ∨
        (x ≠ k.eval env ae ∧ y ≠ k.eval env ae ∧ K.pars x = some y)) →
      CleanJ gs ae dim env off K (.measure q k) K'
  | seq {env : VarEnv} {off : Nat} {K K₁ K' : Know} {a b : Circ} :
      CleanJ gs ae dim env off K a K₁ → CleanJ gs ae dim env off K₁ b K' →
      CleanJ gs ae dim env off K (.seq a b) K'
  | reassoc {env : VarEnv} {off : Nat} {K K' : Know} {a b c : Circ} :
      CleanJ gs ae dim env off K (.seq (.seq a b) c) K' →
      CleanJ gs ae dim env off K (.seq a (.seq b c)) K'
  | cif {env : VarEnv} {off : Nat} {K K₁ K' : Know} {k : GExpr} {b : Circ} :
      CleanJ gs ae dim env off (K.branch (k.eval env ae) true) b K₁ → K'.Le K₁ →
      K'.Le (K.branch (k.eval env ae) false) → CleanJ gs ae dim env off K (.cif k b) K'
  | cifK {env : VarEnv} {off : Nat} {K K₁ K' : Know} {k : GExpr} {b : Circ} :
      CleanJ gs ae dim env off K b K₁ → K'.Le K₁ → K'.Le K → CleanJ gs ae dim env off K (.cif k b) K'
  | cifPar {env : VarEnv} {off : Nat} {K K' : Know} {v : String} {n k : GExpr} {q : GPred}
      {b : Circ} :
      CleanJ gs ae dim env off K (.forRange v (.lit 0) n (.ite q (.cif k b) .skip)) K' →
      CleanJ gs ae dim env off K (.cifPar v n k q b) K'
  | embed {env : VarEnv} {off : Nat} {K K' : Know} {o : GExpr} {b : Circ} :
      CleanJ gs ae dim env (off + o.eval env ae) K b K' → CleanJ gs ae dim env off K (.embed o b) K'
  | ite {env : VarEnv} {off : Nat} {K K' : Know} {p : GPred} {a b : Circ} :
      CleanJ gs ae dim env off K (if p.eval env ae then a else b) K' →
      CleanJ gs ae dim env off K (.ite p a b) K'
  | forRange {env : VarEnv} {off : Nat} {I : Nat → Know} {v : String} {lo hi : GExpr} {b : Circ} :
      (∀ k < hi.eval env ae - lo.eval env ae,
        CleanJ gs ae dim ((v, lo.eval env ae + k) :: env) off (I k) b (I (k + 1))) →
      CleanJ gs ae dim env off (I 0) (.forRange v lo hi b) (I (hi.eval env ae - lo.eval env ae))
  | forRangeH {env : VarEnv} {off : Nat} {I : Nat → Know} {v : String} {lo hi : GExpr}
      {b : Circ} :
      (∀ k < hi.eval env ae - lo.eval env ae,
        CleanJ gs ae dim ((v, lo.eval env ae + k) :: env) off (I k) b (I (k + 1))) →
      CleanJ gs ae dim env off (I 0) (.forRangeH v lo hi b) (I (hi.eval env ae - lo.eval env ae))
  | forRangeDown {env : VarEnv} {off : Nat} {I : Nat → Know} {v : String} {hi : GExpr}
      {b : Circ} :
      (∀ k < hi.eval env ae, CleanJ gs ae dim ((v, k) :: env) off (I (k + 1)) b (I k)) →
      CleanJ gs ae dim env off (I (hi.eval env ae)) (.forRangeDown v hi b) (I 0)
  | call {env : VarEnv} {off : Nat} {K K' : Know} {n : String} {args : List GExpr}
      {d : GadgetDef} : gs.find n = some d → isRev n = false →
      CleanJ gs ae dim (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) off K d.body K' →
      CleanJ gs ae dim env off K (.call n args MapExpr.idM) K'
  | weaken {env : VarEnv} {off : Nat} {K K₀ K' K₁ : Know} {c : Circ} :
      CleanJ gs ae dim env off K c K' → K.Le K₀ → K₁.Le K' →
      CleanJ gs ae dim env off K₀ c K₁

section Sound

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- **The judgment is sound**: every execution of a judged source is a known-facts triple. -/
theorem CleanJ.sound (hgs : GadgetsOK gs) {env : VarEnv} {off : Nat} {K K' : Know} {c : Circ}
    (h : CleanJ gs ae dim env off K c K') :
    ∀ {Cs : BaseCom dim}, GAt gs ae dim env off c Cs → KTriple K Cs K' := by
  induction h with
  | skip hk =>
    intro Cs hg
    rw [GAt.skip_inv hg]
    exact KTriple.skip hk
  | X hb hp =>
    intro Cs hg
    rw [GAt.X_inv hg]
    refine KTriple.x (fun w c hw ↦ ?_) hp
    rcases hb w c hw with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1, h1 ▸ h2⟩
    · exact Or.inr h
  | CX hb hp =>
    intro Cs hg
    rw [GAt.CX_inv hg]
    exact KTriple.cnot hb hp
  | CCX hab hat hbt ht hb hp =>
    intro Cs hg
    rw [GAt.CCX_inv hg]
    refine KTriple.unitary (fun _ _ _ he ↦ CCX_target_inj he ▸ ht)
      (fun w c hw ↦ ⟨keeps_CCX hab hat hbt (Ne.symm (hb w c hw).1), (hb w c hw).2⟩)
      (fun x y hx ↦ ⟨keeps_CCX hab hat hbt (Ne.symm (hp x y hx).1),
        keeps_CCX hab hat hbt (Ne.symm (hp x y hx).2.1), (hp x y hx).2.2⟩)
  | H hb hp =>
    intro Cs hg
    rw [GAt.H_inv hg]
    refine KTriple.unitary (fun a b t hu ↦ absurd hu (H_ne_CCX _ a b t))
      (fun w c hw ↦ ⟨keeps_H (Ne.symm (hb w c hw).1), (hb w c hw).2⟩)
      (fun x y hx ↦ ⟨keeps_H (Ne.symm (hp x y hx).1), keeps_H (Ne.symm (hp x y hx).2.1),
        (hp x y hx).2.2⟩)
  | Rz hk =>
    intro Cs hg
    rw [GAt.Rz_inv hg]
    exact KTriple.unitary (fun a b t hu ↦ absurd hu (Rz_ne_CCX _ _ a b t))
      (fun w c hw ↦ ⟨keeps_Rz _ _ w, hk.1 w c hw⟩)
      (fun x y hx ↦ ⟨keeps_Rz _ _ x, keeps_Rz _ _ y, hk.2 x y hx⟩)
  | cRz hat hk =>
    intro Cs hg
    rw [GAt.cRz_inv hg]
    exact KTriple.unitary (fun a b t hu ↦ absurd hu (controlled_Rz_ne_CCX _ _ _ a b t))
      (fun w c hw ↦ ⟨keeps_cRz hat _ w, hk.1 w c hw⟩)
      (fun x y hx ↦ ⟨keeps_cRz hat _ x, keeps_cRz hat _ y, hk.2 x y hx⟩)
  | measure hb hp =>
    intro Cs hg
    rw [GAt.measure_inv hg]
    exact KTriple.measure hb hp
  | seq _ _ iha ihb =>
    intro Cs hg
    obtain ⟨A, B, hA, hB, rfl⟩ := GAt.seq_inv hg
    exact (iha hA).useq (ihb hB)
  | reassoc _ ih =>
    intro Cs hg
    obtain ⟨A, BC, hA, hBC, rfl⟩ := GAt.seq_inv hg
    obtain ⟨B, C, hB, hC, rfl⟩ := GAt.seq_inv hBC
    exact (ih (GAt.seq (GAt.seq hA hB) hC)).assoc
  | cif _ h₁ h₀ ih =>
    intro Cs hg
    obtain ⟨B, hB, rfl⟩ := GAt.cif_iff.mp hg
    exact KTriple.meas (ih hB) (KTriple.skip (Know.Le.refl _)) h₁ h₀
  | cifK _ h₁ h₀ ih =>
    intro Cs hg
    obtain ⟨B, hB, rfl⟩ := GAt.cif_iff.mp hg
    exact KTriple.meas_keep (ih hB) (KTriple.skip (Know.Le.refl _)) h₁ h₀
  | cifPar _ ih =>
    intro Cs hg
    exact ih (GAt.cifPar_unfold.mp hg)
  | embed _ ih =>
    intro Cs hg
    exact ih (GAt.embed_iff.mp hg)
  | ite _ ih =>
    intro Cs hg
    exact ih (GAt.ite_iff.mp hg)
  | forRange _ ih =>
    intro Cs hg
    obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp hg
    exact KTriple.foldl X _ _ (fun k hk ↦ ih k hk (hX k hk))
  | @forRangeH env off I v lo hi b _ ih =>
    intro Cs hg
    obtain ⟨X, hX, rfl⟩ := GAt.forRangeH_iff.mp hg
    have h := KTriple.foldr X I 0 (hi.eval env ae - lo.eval env ae)
      (fun k _ hk ↦ ih k (by omega) (hX k (by omega)))
    simpa [List.range_eq_range'] using! h
  | forRangeDown _ ih =>
    intro Cs hg
    obtain ⟨X, hX, rfl⟩ := GAt.forRangeDown_iff.mp hg
    exact KTriple.foldlRev X _ _ (fun k hk ↦ ih k hk (hX k hk))
  | call hd hr _ ih =>
    intro Cs hg
    exact ih ((GAt.call_iff gs ae dim hgs hd hr _ _ Cs).mp hg)
  | weaken _ h₀ h₁ ih =>
    intro Cs hg
    exact (ih hg).weaken h₀ h₁

/-- **The premise from the judgment**: a judged source's executions have clean Toffoli targets on
every set of inputs with the start facts. -/
theorem CleanJ.ccxClean (hgs : GadgetsOK gs) {env : VarEnv} {off : Nat} {K K' : Know} {c : Circ}
    (h : CleanJ gs ae dim env off K c K') {Cs : BaseCom dim} (hg : GAt gs ae dim env off c Cs)
    {S : DensityMat dim → Prop} (hS : ∀ ρ, S ρ → K.Holds ρ) : CcxClean S Cs :=
  (h.sound hgs hg).ccxClean hS

end Sound

/-! ## Contract vocabulary

A gadget contract states, for every `K` meeting a precondition, a judgment from `K` to `K` with the
wires the gadget writes forgotten (`Know.forget`) and the wires it returns to `|0⟩` known again
(`Know.zeroOn`).  The simp lemmas below turn the side conditions of the rules into arithmetic on
wire indices. -/

/-- `K` with the wires of `F` forgotten: no bit of a wire of `F`, no agreement that touches `F`. -/
def Know.forget (F : Nat → Bool) (K : Know) : Know :=
  ⟨fun w ↦ if F w then none else K.bits w,
   fun x ↦ if F x then none else (K.pars x).bind (fun y ↦ if F y then none else some y)⟩

/-- `K` with the wires of `L` known at `0`. -/
def Know.zeroOn (L : Nat → Bool) (K : Know) : Know :=
  ⟨fun w ↦ if L w then some false else K.bits w, K.pars⟩

/-- `K` with wire `v` known to hold `b`. -/
def Know.setBit (K : Know) (v : Nat) (b : Bool) : Know := ⟨withBit K.bits v b, K.pars⟩

@[simp] theorem Know.forget_bits {F : Nat → Bool} {K : Know} {w : Nat} {c : Bool} :
    (K.forget F).bits w = some c ↔ F w = false ∧ K.bits w = some c := by
  simp only [Know.forget]
  cases F w <;> simp

@[simp] theorem Know.forget_pars {F : Nat → Bool} {K : Know} {x y : Nat} :
    (K.forget F).pars x = some y ↔ F x = false ∧ F y = false ∧ K.pars x = some y := by
  simp only [Know.forget]
  constructor
  · intro h
    split_ifs at h with h1
    obtain ⟨z, hz, h2⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h2 with h3
    cases h2
    exact ⟨by simpa using! h1, by simpa using! h3, hz⟩
  · rintro ⟨h1, h2, h3⟩
    rw [ite_eq_right (by simp [h1]), h3]
    simp [h2]

@[simp] theorem Know.zeroOn_bits {L : Nat → Bool} {K : Know} {w : Nat} {c : Bool} :
    (K.zeroOn L).bits w = some c ↔ (L w = true ∧ c = false) ∨ (L w = false ∧ K.bits w = some c) := by
  simp only [Know.zeroOn]
  cases L w <;> simp [eq_comm]

@[simp] theorem Know.zeroOn_pars {L : Nat → Bool} {K : Know} : (K.zeroOn L).pars = K.pars := rfl

@[simp] theorem Know.setBit_bits {K : Know} {v w : Nat} {b c : Bool} :
    (K.setBit v b).bits w = some c ↔ (w = v ∧ c = b) ∨ (w ≠ v ∧ K.bits w = some c) := by
  simp only [Know.setBit, withBit]
  by_cases h : w = v <;> simp [h, eq_comm]

@[simp] theorem Know.setBit_pars {K : Know} {v : Nat} {b : Bool} : (K.setBit v b).pars = K.pars :=
  rfl

/-- Forgetting wires weakens a knowledge. -/
theorem Know.forget_le (F : Nat → Bool) (K : Know) : (K.forget F).Le K :=
  ⟨fun _ _ h ↦ (Know.forget_bits.mp h).2, fun _ _ h ↦ (Know.forget_pars.mp h).2.2⟩

/-- Close a goal built from arithmetic on wire indices, known bits and agreements of the start, by
`∧` and `∨`. -/
syntax "know_close" : tactic
macro_rules
  | `(tactic| know_close) => `(tactic| first
      | omega
      | assumption
      | rfl
      | trivial
      | (exfalso; omega)
      | (refine ⟨?_, ?_⟩ <;> know_close)
      | (left; know_close)
      | (right; know_close)
      | (intro _; (try casesm* _ ∧ _, _ ∨ _) <;> know_close)
      | (exfalso; simp_all only [and_true, true_and, and_false, false_and, or_false, false_or,
          or_true, true_or, not_true_eq_false, not_false_eq_true, Bool.false_eq_true,
          Bool.true_eq_false] <;> omega))

/-- **The side conditions of a contract proof**: unfold what is known into arithmetic on wire
indices (agreements by `Know.forget_pars`, bits by splitting the conditionals of `Know.forget`,
`Know.zeroOn` and `Know.setBit`) and close it. -/
macro "know_tac" : tactic => `(tactic| (
  intro _ _ h
  try simp only [Know.forget_pars, Know.zeroOn_pars, Know.setBit_pars, decide_eq_false_iff_not,
    decide_eq_true_eq] at h ⊢
  try simp only [Know.forget, Know.zeroOn, Know.setBit, withBit] at h ⊢
  try split_ifs at h ⊢
  all_goals (try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true,
    Option.some.injEq, reduceCtorEq, ne_eq] at *)
  all_goals (try casesm* _ ∧ _, _ ∨ _)
  all_goals (try subst_vars)
  all_goals know_close))

/-- `K'.Le K`, by `know_tac` on both halves. -/
macro "le_tac" : tactic => `(tactic| (refine ⟨?_, ?_⟩ <;> know_tac))

/-- The wires of `K` known at `0` include `Z`: a contract's precondition. -/
def ZeroOn (K : Know) (Z : Nat → Bool) : Prop := ∀ w, Z w = true → K.bits w = some false

/-- A known-`0` goal at one wire, from a precondition `h : ZeroOn K Z`. -/
syntax "bit_close" term : tactic
macro_rules
  | `(tactic| bit_close $h) => `(tactic| first
      | omega
      | rfl
      | trivial
      | (apply $h; simp only [decide_eq_true_eq]; omega)
      | (refine ⟨?_, ?_⟩ <;> bit_close $h)
      | (left; bit_close $h)
      | (right; bit_close $h))

/-- A known-`0` goal at one wire of a state built from `K`, from `h : ZeroOn K Z`. -/
macro "bit_tac" h:term : tactic => `(tactic| (
  try simp only [Know.forget_bits, Know.zeroOn_bits, Know.setBit_bits, decide_eq_false_iff_not,
    decide_eq_true_eq, ne_eq]
  bit_close $h))

/-- The closers of the side goals of a contract proof. -/
macro "side_tac" : tactic => `(tactic| first
  | omega
  | (simp only [decide_eq_true_eq]; omega)
  | (simp only [decide_eq_true_eq, or_true])
  | know_tac
  | le_tac)

/-- Evaluate the index expressions of a gadget body at its arguments (`nexpr_eval`, the lookups of
`nexpr_env`, the string comparisons of the lookups, `GPred.eval`), with extra rewrites. -/
syntax "ev_simp" (" [" Lean.Parser.Tactic.simpArg,* "]")? (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| ev_simp [$ts,*] $[$loc]?) => `(tactic| (try simp only [nexpr_eval, nexpr_env,
      FormalRV.Symbolic.ScalarEnv.get_cons, List.zipWith, List.zip, List.map, List.cons_append,
      List.nil_append, ↓reduceIte, eq_self_iff_true, String.reduceEq, String.reduceBEq,
      GPred.eval, bne_iff_ne, beq_iff_eq, ne_eq, not_not, $ts,*] $[$loc]?))
  | `(tactic| ev_simp $[$loc]?) => `(tactic| (try simp only [nexpr_eval, nexpr_env,
      FormalRV.Symbolic.ScalarEnv.get_cons, List.zipWith, List.zip, List.map, List.cons_append,
      List.nil_append, ↓reduceIte, eq_self_iff_true, String.reduceEq, String.reduceBEq,
      GPred.eval, bne_iff_ne, beq_iff_eq, ne_eq, not_not] $[$loc]?))

/-! ### The coarse state of a register

`K.coarse T Z R`: every wire below `T` (the qubits) and every wire of `R` (records written)
forgotten, the wires of `Z` (the lanes some Toffoli writes, all below `T`) known at `0`.  A gadget
that returns its lanes to `|0⟩` and writes records only in `R` meets a contract with this end
(`Know.coarse_of`); a sequence of such gadgets composes (`Know.coarse_twice`, `zeroOn_coarse`). -/

/-- The coarse state: the wires below `T` and those of `R` forgotten, those of `Z` known at `0`. -/
def Know.coarse (T : Nat) (Z R : Nat → Bool) (K : Know) : Know :=
  (K.forget (fun w ↦ decide (w < T) || R w)).zeroOn Z

/-- Two coarse steps know no more than one over both record sets. -/
theorem Know.coarse_twice {T : Nat} {Z R₁ R₂ : Nat → Bool} (K : Know) :
    (K.coarse T Z (fun w ↦ R₁ w || R₂ w)).Le ((K.coarse T Z R₁).coarse T Z R₂) := by
  refine ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
  · simp only [Know.coarse, Know.zeroOn_bits, Know.forget_bits, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hw ⊢
    rcases hw with ⟨h1, rfl⟩ | ⟨h1, ⟨h2, h3, h4⟩, h5⟩
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨h1, ⟨h2, h4⟩, Or.inr ⟨h1, ⟨h2, h3⟩, h5⟩⟩
  · simp only [Know.coarse, Know.zeroOn_pars, Know.forget_pars, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hx ⊢
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := hx
    exact ⟨⟨h1, h3⟩, ⟨h4, h6⟩, ⟨h1, h2⟩, ⟨h4, h5⟩, h7⟩

/-- A coarse step keeps the lanes and the records it does not write at `0`. -/
theorem zeroOn_coarse {T : Nat} {Z R R' : Nat → Bool} {K : Know} (hK : ZeroOn K (fun w ↦ Z w || R' w))
    (hR : ∀ w, R' w = true → R w = false ∧ T ≤ w) :
    ZeroOn (K.coarse T Z R) (fun w ↦ Z w || R' w) := by
  intro w hw
  simp only [Know.coarse, Know.zeroOn_bits, Know.forget_bits, Bool.or_eq_true,
    Bool.or_eq_false_iff, decide_eq_false_iff_not] at hw ⊢
  by_cases hz : Z w = true
  · exact Or.inl ⟨hz, trivial⟩
  · have hr : R' w = true := by simpa [hz] using! hw
    exact Or.inr ⟨by simpa using! hz, ⟨by have := (hR w hr).2; omega, (hR w hr).1⟩,
      hK w (by simp [hr])⟩

/-- **A precise end gives the coarse end**: what the gadget forgets is below `T` or in `R`, the
lanes it knows at `0` are lanes, and every other lane it leaves untouched. -/
theorem Know.coarse_of {T : Nat} {Z R F L : Nat → Bool} {K : Know} (hK : ZeroOn K Z)
    (hF : ∀ w, F w = true → w < T ∨ R w = true) (hL : ∀ w, L w = true → Z w = true)
    (hZ : ∀ w, Z w = true → L w = true ∨ F w = false) :
    (K.coarse T Z R).Le ((K.forget F).zeroOn L) := by
  refine ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
  · simp only [Know.coarse, Know.zeroOn_bits, Know.forget_bits, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hw ⊢
    rcases hw with ⟨hz, rfl⟩ | ⟨hz, ⟨h1, h2⟩, h3⟩
    · rcases hZ w hz with hl | hf
      · exact Or.inl ⟨hl, rfl⟩
      · by_cases hl : L w = true
        · exact Or.inl ⟨hl, rfl⟩
        · exact Or.inr ⟨by simpa using! hl, hf, hK w hz⟩
    · have hl : L w = false := by
        by_contra h; exact absurd (hL w (by simpa using! h)) (by simp [hz])
      have hf : F w = false := by
        by_contra h
        rcases hF w (by simpa using! h) with h' | h'
        · exact h1 h'
        · simp [h'] at h2
      exact Or.inr ⟨hl, hf, h3⟩
  · simp only [Know.coarse, Know.zeroOn_pars, Know.forget_pars, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hx ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hx
    refine ⟨?_, ?_, h5⟩
    · by_contra h
      rcases hF x (by simpa using! h) with h' | h'
      · exact h1 h'
      · simp [h'] at h2
    · by_contra h
      rcases hF y (by simpa using! h) with h' | h'
      · exact h3 h'
      · simp [h'] at h4

/-- Forgetting more records knows less. -/
theorem Know.coarse_mono {T : Nat} {Z R R' : Nat → Bool} {K : Know} (h : ∀ w, R w = true → R' w = true) :
    (K.coarse T Z R').Le (K.coarse T Z R) := by
  refine ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
  · simp only [Know.coarse, Know.zeroOn_bits, Know.forget_bits, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hw ⊢
    rcases hw with ⟨h1, rfl⟩ | ⟨h1, ⟨h2, h3⟩, h4⟩
    · exact Or.inl ⟨h1, rfl⟩
    · exact Or.inr ⟨h1, ⟨h2, by by_contra hc; simp [h w (by simpa using! hc)] at h3⟩, h4⟩
  · simp only [Know.coarse, Know.zeroOn_pars, Know.forget_pars, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hx ⊢
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hx
    exact ⟨⟨h1, by by_contra hc; simp [h x (by simpa using! hc)] at h2⟩,
      ⟨h3, by by_contra hc; simp [h y (by simpa using! hc)] at h4⟩, h5⟩

/-- A coarse state knows nothing a state with its lanes at `0` does not. -/
theorem Know.coarse_le_self {T : Nat} {Z R : Nat → Bool} {K : Know} (hK : ZeroOn K Z) :
    (K.coarse T Z R).Le K := by
  have h := Know.coarse_of (T := T) (R := R) (F := fun _ ↦ false) (L := fun _ ↦ false) hK
    (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) (fun _ _ ↦ Or.inr rfl)
  refine h.trans ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
  · simpa [Know.zeroOn_bits, Know.forget_bits] using! hw
  · simpa [Know.zeroOn_pars, Know.forget_pars] using! hx

/-- A coarse state has its lanes at `0`. -/
theorem zeroOn_coarse_lanes {T : Nat} {Z R : Nat → Bool} {K : Know} :
    ZeroOn (K.coarse T Z R) Z := by
  intro w hw
  simp only [Know.coarse, Know.zeroOn_bits]
  exact Or.inl ⟨hw, trivial⟩

/-- **A coarse step after a coarse state**: a gadget run on `K.coarse T Z R₁` whose precise end
forgets wires below `T` or records of `R₂` and returns its lanes ends in `K.coarse T Z R` when `R`
holds both record sets. -/
theorem Know.coarse_step {T : Nat} {Z R₁ R₂ R F L : Nat → Bool} {K : Know}
    (hR : ∀ w, (R₁ w || R₂ w) = true → R w = true)
    (hF : ∀ w, F w = true → w < T ∨ R₂ w = true) (hL : ∀ w, L w = true → Z w = true)
    (hZ : ∀ w, Z w = true → L w = true ∨ F w = false) :
    (K.coarse T Z R).Le (((K.coarse T Z R₁).forget F).zeroOn L) :=
  (Know.coarse_mono hR).trans ((Know.coarse_twice K).trans
    (Know.coarse_of zeroOn_coarse_lanes hF hL hZ))

/-! ### Tracking a state against its start

`ZeroOn S Z` and `Agree T R K S` (the state `S` knows what the start `K` knew on the wires above `T`
outside `R`) are kept step by step (`zeroOn_forget`, `zeroOn_zeroOn`, `Agree.forget`,
`Agree.zeroOn`); at the end they give the coarse end (`Know.coarse_le_of`). -/

/-- `S` knows what `K` knew of every wire at or above `T` outside `R`. -/
def Agree (T : Nat) (R : Nat → Bool) (K S : Know) : Prop :=
  (∀ w c, T ≤ w → R w = false → K.bits w = some c → S.bits w = some c) ∧
    (∀ x y, T ≤ x → T ≤ y → R x = false → R y = false → K.pars x = some y → S.pars x = some y)

/-- A knowledge agrees with itself. -/
theorem Agree.refl (T : Nat) (R : Nat → Bool) (K : Know) : Agree T R K K :=
  ⟨fun _ _ _ _ h ↦ h, fun _ _ _ _ _ _ h ↦ h⟩

/-- Forgetting wires below `T` or in `R` keeps an agreement. -/
theorem Agree.forget {T : Nat} {R F : Nat → Bool} {K S : Know} (h : Agree T R K S)
    (hF : ∀ w, F w = true → w < T ∨ R w = true) : Agree T R K (S.forget F) := by
  have hF' : ∀ w, T ≤ w → R w = false → F w = false := fun w h1 h2 ↦ by
    by_contra hc
    rcases hF w (by simpa using! hc) with h3 | h3
    · omega
    · simp [h3] at h2
  exact ⟨fun w c h1 h2 h3 ↦ Know.forget_bits.mpr ⟨hF' w h1 h2, h.1 w c h1 h2 h3⟩,
    fun x y h1 h2 h3 h4 h5 ↦ Know.forget_pars.mpr ⟨hF' x h1 h3, hF' y h2 h4, h.2 x y h1 h2 h3 h4 h5⟩⟩

/-- Setting wires below `T` to `0` keeps an agreement. -/
theorem Agree.zeroOn {T : Nat} {R L : Nat → Bool} {K S : Know} (h : Agree T R K S)
    (hL : ∀ w, L w = true → w < T) : Agree T R K (S.zeroOn L) := by
  have hL' : ∀ w, T ≤ w → L w = false := fun w h1 ↦ by
    by_contra hc; have := hL w (by simpa using! hc); omega
  exact ⟨fun w c h1 h2 h3 ↦ Know.zeroOn_bits.mpr (Or.inr ⟨hL' w h1, h.1 w c h1 h2 h3⟩),
    fun x y h1 h2 h3 h4 h5 ↦ by rw [Know.zeroOn_pars]; exact h.2 x y h1 h2 h3 h4 h5⟩

/-- An agreement outside `R` is an agreement outside every larger `R'`. -/
theorem Agree.mono {T : Nat} {R R' : Nat → Bool} {K S : Know} (h : Agree T R K S)
    (hR : ∀ w, R w = true → R' w = true) : Agree T R' K S := by
  have hR' : ∀ w, R' w = false → R w = false := fun w h1 ↦ by
    by_contra hc; simp [hR w (by simpa using! hc)] at h1
  exact ⟨fun w c h1 h2 h3 ↦ h.1 w c h1 (hR' w h2) h3,
    fun x y h1 h2 h3 h4 h5 ↦ h.2 x y h1 h2 (hR' x h3) (hR' y h4) h5⟩

/-- Agreements compose. -/
theorem Agree.trans {T : Nat} {R : Nat → Bool} {K S S' : Know} (h₁ : Agree T R K S)
    (h₂ : Agree T R S S') : Agree T R K S' :=
  ⟨fun w c h1 h2 h3 ↦ h₂.1 w c h1 h2 (h₁.1 w c h1 h2 h3),
    fun x y h1 h2 h3 h4 h5 ↦ h₂.2 x y h1 h2 h3 h4 (h₁.2 x y h1 h2 h3 h4 h5)⟩

/-- The coarse state of `K` agrees with `K` outside what it forgets. -/
theorem Agree.coarse {T : Nat} {Z R : Nat → Bool} (K : Know) (hZ : ∀ w, Z w = true → w < T) :
    Agree T R K (K.coarse T Z R) :=
  ((Agree.refl T R K).forget (fun w h ↦ by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h)).zeroOn hZ

/-- **The coarse end from a tracked state**: a state with the lanes at `0` that agrees with the
start above `T` outside `R` knows everything the coarse state does. -/
theorem Know.coarse_le_of {T : Nat} {Z R : Nat → Bool} {K S : Know} (hS : ZeroOn S Z)
    (hA : Agree T R K S) : (K.coarse T Z R).Le S := by
  refine ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
  · simp only [Know.coarse, Know.zeroOn_bits, Know.forget_bits, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hw
    rcases hw with ⟨hz, rfl⟩ | ⟨-, ⟨h1, h2⟩, h3⟩
    · exact hS w hz
    · exact hA.1 w c (by omega) h2 h3
  · simp only [Know.coarse, Know.zeroOn_pars, Know.forget_pars, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hx
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hx
    exact hA.2 x y (by omega) (by omega) h2 h4 h5

/-- Knowing a set of wires at `0` knows every subset at `0`. -/
theorem zeroOn_mono {K : Know} {Z₁ Z₂ : Nat → Bool} (h : ZeroOn K Z₁)
    (hZ : ∀ w, Z₂ w = true → Z₁ w = true) : ZeroOn K Z₂ :=
  fun w hw ↦ h w (hZ w hw)

/-- Forgetting wires outside `Z` keeps `Z` at `0`. -/
theorem zeroOn_forget {K : Know} {Z F : Nat → Bool} (h : ZeroOn K Z)
    (hF : ∀ w, Z w = true → F w = false) : ZeroOn (K.forget F) Z :=
  fun w hw ↦ Know.forget_bits.mpr ⟨hF w hw, h w hw⟩

/-- Setting the wires of `L` to `0` in a knowledge with `Z₁` at `0` knows every wire of `L` or `Z₁`
at `0`. -/
theorem zeroOn_zeroOn {K : Know} {Z Z₁ L : Nat → Bool} (h : ZeroOn K Z₁)
    (hZ : ∀ w, Z w = true → L w = true ∨ Z₁ w = true) : ZeroOn (K.zeroOn L) Z := by
  intro w hw
  rcases hZ w hw with hl | hz
  · exact Know.zeroOn_bits.mpr (Or.inl ⟨hl, rfl⟩)
  · by_cases hl : L w = true
    · exact Know.zeroOn_bits.mpr (Or.inl ⟨hl, rfl⟩)
    · exact Know.zeroOn_bits.mpr (Or.inr ⟨by simpa using! hl, h w hz⟩)

/-- A bit outside the forgotten wires is kept. -/
theorem Know.bits_forget {K : Know} {F : Nat → Bool} {w : Nat} {c : Bool} (h : K.bits w = some c)
    (hF : F w = false) : (K.forget F).bits w = some c :=
  Know.forget_bits.mpr ⟨hF, h⟩

/-- An agreement between two wires outside the forgotten wires is kept. -/
theorem Know.pars_forget {K : Know} {F : Nat → Bool} {x y : Nat} (h : K.pars x = some y)
    (hx : F x = false) (hy : F y = false) : (K.forget F).pars x = some y :=
  Know.forget_pars.mpr ⟨hx, hy, h⟩

/-- A bit outside the zeroed wires is kept. -/
theorem Know.bits_zeroOn {K : Know} {L : Nat → Bool} {w : Nat} {c : Bool} (h : K.bits w = some c)
    (hL : L w = false) : (K.zeroOn L).bits w = some c :=
  Know.zeroOn_bits.mpr (Or.inr ⟨hL, h⟩)

/-- Forgetting more knows less. -/
theorem Know.forget_mono {K : Know} {F G : Nat → Bool} (h : ∀ w, F w = true → G w = true) :
    (K.forget G).Le (K.forget F) := by
  refine ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := Know.forget_bits.mp hw
    exact Know.forget_bits.mpr ⟨by by_contra hc; simp [h w (by simpa using! hc)] at h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := Know.forget_pars.mp hx
    exact Know.forget_pars.mpr ⟨by by_contra hc; simp [h x (by simpa using! hc)] at h1,
      by by_contra hc; simp [h y (by simpa using! hc)] at h2, h3⟩

/-- `Know.coarse_step` for a gadget whose end only forgets. -/
theorem Know.coarse_step_forget {T : Nat} {Z R₁ R₂ R F : Nat → Bool} {K : Know}
    (hR : ∀ w, (R₁ w || R₂ w) = true → R w = true)
    (hF : ∀ w, F w = true → w < T ∨ R₂ w = true) (hZ : ∀ w, Z w = true → F w = false) :
    (K.coarse T Z R).Le ((K.coarse T Z R₁).forget F) :=
  (Know.coarse_step (L := fun _ ↦ false) hR hF (fun _ h ↦ by simp at h)
    (fun w h ↦ Or.inr (hZ w h))).trans ⟨fun w c h ↦ by
      rcases Know.zeroOn_bits.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
      · simp at h1
      · exact h2, fun x y h ↦ by rwa [Know.zeroOn_pars] at h⟩

section Rules

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- A call with the identity placement, judged on the body the environment holds for it. -/
theorem CleanJ.call_find {env : VarEnv} {off : Nat} {K K' : Know} {n : String} {args : List GExpr}
    (hex : ∃ d, gs.find n = some d) (hr : isRev n = false)
    (h : ∀ d, gs.find n = some d →
      CleanJ gs ae dim (d.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env) off K d.body K') :
    CleanJ gs ae dim env off K (.call n args MapExpr.idM) K' := by
  obtain ⟨d, hd⟩ := hex
  exact CleanJ.call hd hr (h d hd)

/-- **A measured reset**: `q` measured into a record `k` known at `0`, then a branch on `k`.  The
branch runs with `q` known at `1`, the untaken side has `q` at `0`; the wires `G` (which hold `q` and
`k`) are forgotten on both sides. -/
theorem CleanJ.mreset {env : VarEnv} {off : Nat} {K K₁ K' : Know} {q k : GExpr} {b : Circ}
    {G : Nat → Bool} (hk : K.bits (k.eval env ae) = some false)
    (hqk : off + q.eval env ae ≠ k.eval env ae) (hGk : G (k.eval env ae) = true)
    (hGq : G (off + q.eval env ae) = true)
    (hb : CleanJ gs ae dim env off ((K.forget G).setBit (off + q.eval env ae) true) b K₁)
    (h₁ : K'.Le K₁) (h₀ : K'.Le ((K.forget G).setBit (off + q.eval env ae) false)) :
    CleanJ gs ae dim env off K (.seq (.measure q k) (.cif k b)) K' := by
  set Km : Know := ⟨(K.forget G).bits,
    fun x ↦ if x = k.eval env ae then some (off + q.eval env ae) else (K.forget G).pars x⟩ with hKm
  have hbr : ∀ c : Bool, ((K.forget G).setBit (off + q.eval env ae) c).Le
      (Km.branch (k.eval env ae) c) := by
    intro c
    refine ⟨fun w c' hw ↦ ?_, fun x y hx ↦ ?_⟩
    · simp only [Know.setBit_bits, Know.forget_bits] at hw
      simp only [Know.branch, hKm]
      rcases hw with ⟨rfl, rfl⟩ | ⟨hne, hG, hv⟩
      · have h1 : (K.forget G).pars (off + q.eval env ae) ≠ some (k.eval env ae) := by
          intro h; simp [Know.forget_pars, hGq] at h
        simp [hqk, h1]
      · have hwk : w ≠ k.eval env ae := by intro h; subst h; simp [hGk] at hG
        have h1 : (K.forget G).pars w ≠ some (k.eval env ae) := by
          intro h; simp [Know.forget_pars, hGk] at h
        have h2 : off + q.eval env ae ≠ w := fun h ↦ hne h.symm
        simp [hwk, h1, h2, Know.forget_bits, hG, hv]
    · simp only [Know.setBit_pars] at hx
      have hxk : x ≠ k.eval env ae := by
        intro h; subst h; simp [Know.forget_pars, hGk] at hx
      simp only [Know.branch, hKm, ite_eq_right hxk]
      exact hx
  refine CleanJ.seq (K₁ := Km) (CleanJ.measure (fun w c hw ↦ ?_) (fun x y hx ↦ ?_))
    (CleanJ.cif (K₁ := K₁) (CleanJ.weaken hb (hbr true) (Know.Le.refl _)) h₁
      (h₀.trans (hbr false)))
  · simp only [hKm, Know.forget_bits] at hw
    exact ⟨fun h ↦ by rw [h, hGk] at hw; simp at hw, hw.2⟩
  · simp only [hKm] at hx
    split_ifs at hx with hxk
    · cases hx
      subst hxk
      exact Or.inl ⟨rfl, rfl, hqk, hk⟩
    · obtain ⟨h1, h2, h3⟩ := Know.forget_pars.mp hx
      exact Or.inr ⟨hxk, fun h ↦ by rw [h, hGk] at h2; simp at h2, h3⟩

/-- A loop judged along a chain `I`, from any start the chain's first link knows no more than, to
any end that knows no more than its last. -/
theorem CleanJ.forRange_le {env : VarEnv} {off : Nat} {K K' : Know} (I : Nat → Know) {v : String}
    {lo hi : GExpr} {b : Circ}
    (hs : ∀ k < hi.eval env ae - lo.eval env ae,
      CleanJ gs ae dim ((v, lo.eval env ae + k) :: env) off (I k) b (I (k + 1)))
    (h₀ : (I 0).Le K) (h₁ : K'.Le (I (hi.eval env ae - lo.eval env ae))) :
    CleanJ gs ae dim env off K (.forRange v lo hi b) K' :=
  CleanJ.weaken (CleanJ.forRange hs) h₀ h₁

/-- The head-first loop, along a chain. -/
theorem CleanJ.forRangeH_le {env : VarEnv} {off : Nat} {K K' : Know} (I : Nat → Know) {v : String}
    {lo hi : GExpr} {b : Circ}
    (hs : ∀ k < hi.eval env ae - lo.eval env ae,
      CleanJ gs ae dim ((v, lo.eval env ae + k) :: env) off (I k) b (I (k + 1)))
    (h₀ : (I 0).Le K) (h₁ : K'.Le (I (hi.eval env ae - lo.eval env ae))) :
    CleanJ gs ae dim env off K (.forRangeH v lo hi b) K' :=
  CleanJ.weaken (CleanJ.forRangeH hs) h₀ h₁

/-- The descending loop, along a chain run backwards. -/
theorem CleanJ.forRangeDown_le {env : VarEnv} {off : Nat} {K K' : Know} (I : Nat → Know)
    {v : String} {hi : GExpr} {b : Circ}
    (hs : ∀ k < hi.eval env ae, CleanJ gs ae dim ((v, k) :: env) off (I (k + 1)) b (I k))
    (h₀ : (I (hi.eval env ae)).Le K) (h₁ : K'.Le (I 0)) :
    CleanJ gs ae dim env off K (.forRangeDown v hi b) K' :=
  CleanJ.weaken (CleanJ.forRangeDown hs) h₀ h₁

/-- A sequence whose first part ends where it starts. -/
theorem CleanJ.seqK {env : VarEnv} {off : Nat} {K K' : Know} {a b : Circ}
    (ha : CleanJ gs ae dim env off K a K) (hb : CleanJ gs ae dim env off K b K') :
    CleanJ gs ae dim env off K (.seq a b) K' :=
  CleanJ.seq ha hb

/-- A measurement of `q` into `k` and a branch on `k` that flips `q`: `q` and `k` are forgotten,
nothing else changes. -/
theorem CleanJ.mx {env : VarEnv} {off : Nat} {K : Know} {q k : GExpr} :
    CleanJ gs ae dim env off K (.seq (.measure q k) (.cif k (.X q)))
      ((K.forget (fun w ↦ decide (w = off + q.eval env ae))).forget
        (fun w ↦ decide (w = k.eval env ae))) :=
  CleanJ.seq (CleanJ.measure (by know_tac) (by know_tac))
    (CleanJ.cifK (CleanJ.X (by know_tac) (by know_tac)) (Know.Le.refl _) (Know.Le.refl _))

/-- `H q`, then `CleanJ.mx`. -/
theorem CleanJ.hmx {env : VarEnv} {off : Nat} {K : Know} {q k : GExpr} :
    CleanJ gs ae dim env off K (.seq (.H q) (.seq (.measure q k) (.cif k (.X q))))
      ((K.forget (fun w ↦ decide (w = off + q.eval env ae))).forget
        (fun w ↦ decide (w = k.eval env ae))) :=
  CleanJ.seq (K₁ := K.forget (fun w ↦ decide (w = off + q.eval env ae)))
    (CleanJ.H (by know_tac) (by know_tac))
    (CleanJ.weaken CleanJ.mx (Know.Le.refl _) (by le_tac))

/-- **A measured reset with a phase fix-up**: `H q`, `q` measured into a record `r` known at `0`,
then a branch on `r` that applies a controlled phase and flips `q`.  The record is forgotten and
`q` ends at `0`. -/
theorem CleanJ.hmrz {env : VarEnv} {off : Nat} {K : Know} {q r c t z : GExpr} {e rr : Nat}
    (hq : off + q.eval env ae = e) (hr : r.eval env ae = rr)
    (hct : off + c.eval env ae ≠ off + t.eval env ae) (hk : K.bits rr = some false)
    (hqr : e ≠ rr) :
    CleanJ gs ae dim env off K
      (.seq (.H q) (.seq (.measure q r) (.cif r (.seq (.ctrl c (.Rz t z)) (.X q)))))
      ((K.forget (fun w ↦ decide (w = e ∨ w = rr))).setBit e false) := by
  subst hq hr
  refine CleanJ.seq (K₁ := K.forget (fun w ↦ decide (w = off + q.eval env ae)))
    (CleanJ.H (by know_tac) (by know_tac))
    (CleanJ.mreset (G := fun w ↦ decide (w = off + q.eval env ae ∨ w = r.eval env ae))
      ?_ hqr (by simp) (by simp)
      (CleanJ.seqK (CleanJ.cRz hct (Know.Le.refl _)) (CleanJ.X (K' := ((K.forget
        (fun w ↦ decide (w = off + q.eval env ae))).forget
        (fun w ↦ decide (w = off + q.eval env ae ∨ w = r.eval env ae))).setBit
        (off + q.eval env ae) false) (by know_tac) (by know_tac))) (by le_tac) (by le_tac))
  simp only [Know.forget_bits, decide_eq_false_iff_not]
  exact ⟨fun h ↦ hqr h.symm, hk⟩

/-- A `CNOT` onto a wire of `F`, from a state with the wires of `F` forgotten, keeps it. -/
theorem CleanJ.CX_forget {env : VarEnv} {off : Nat} {K : Know} {F : Nat → Bool} {a t : GExpr}
    (ht : F (off + t.eval env ae) = true) :
    CleanJ gs ae dim env off (K.forget F) (.CX a t) (K.forget F) :=
  CleanJ.CX (fun w b hw ↦ Or.inr ⟨fun h ↦ by
      rw [h] at hw; simp [Know.forget_bits, ht] at hw, hw⟩)
    (fun x y hx ↦ Or.inr ⟨fun h ↦ by rw [h] at hx; simp [Know.forget_pars, ht] at hx,
      fun h ↦ by rw [h] at hx; simp [Know.forget_pars, ht] at hx, hx⟩)

/-- An `H` on a forgotten wire keeps the state. -/
theorem CleanJ.H_forget {env : VarEnv} {off : Nat} {K : Know} {F : Nat → Bool} {q : GExpr}
    (hq : F (off + q.eval env ae) = true) :
    CleanJ gs ae dim env off (K.forget F) (.H q) (K.forget F) :=
  CleanJ.H (fun w b hw ↦ ⟨fun h ↦ by rw [h] at hw; simp [Know.forget_bits, hq] at hw, hw⟩)
    (fun x y hx ↦ ⟨fun h ↦ by rw [h] at hx; simp [Know.forget_pars, hq] at hx,
      fun h ↦ by rw [h] at hx; simp [Know.forget_pars, hq] at hx, hx⟩)

/-- An `X` on a forgotten wire keeps the state. -/
theorem CleanJ.X_forget {env : VarEnv} {off : Nat} {K : Know} {F : Nat → Bool} {q : GExpr}
    (hq : F (off + q.eval env ae) = true) :
    CleanJ gs ae dim env off (K.forget F) (.X q) (K.forget F) :=
  CleanJ.X (fun w b hw ↦ Or.inr ⟨fun h ↦ by rw [h] at hw; simp [Know.forget_bits, hq] at hw, hw⟩)
    (fun x y hx ↦ ⟨fun h ↦ by rw [h] at hx; simp [Know.forget_pars, hq] at hx,
      fun h ↦ by rw [h] at hx; simp [Know.forget_pars, hq] at hx, hx⟩)

/-- A loop whose body keeps a state. -/
theorem CleanJ.loop_const {env : VarEnv} {off : Nat} {K : Know} {v : String} {lo hi : GExpr}
    {b : Circ}
    (hs : ∀ k < hi.eval env ae - lo.eval env ae,
      CleanJ gs ae dim ((v, lo.eval env ae + k) :: env) off K b K) :
    CleanJ gs ae dim env off K (.forRange v lo hi b) K :=
  CleanJ.forRange_le (fun _ ↦ K) hs (Know.Le.refl _) (Know.Le.refl _)

end Rules

#verify_clean suppEq_CNOT
#verify_clean suppAt_CNOT_of_suppEq
#verify_clean suppEq_measure
#verify_clean keeps_CCX
#verify_clean keeps_cRz
#verify_clean KTriple.cnot
#verify_clean KTriple.measure
#verify_clean KTriple.meas
#verify_clean CleanJ.sound
#verify_clean CleanJ.ccxClean
#verify_clean CleanJ.mreset

end FormalRV.Descent.Passes
