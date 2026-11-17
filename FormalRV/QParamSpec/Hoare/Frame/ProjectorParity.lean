import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.Core.UnitarySem.WirePermutation
import FormalRV.Core.GateToUComDef

/-!
# A command's channel against the basis projectors of a wire

`ChanPar q p C`: the channel of `C` moves the basis projectors of the wire `q` through, on either
side, flipping the bit when `p` holds,

    c_eval C (P_b · ρ) = P_{b ⊕ p} · c_eval C ρ        c_eval C (ρ · P_b) = c_eval C ρ · P_{b ⊕ p}.

At `p = false` the command reads `q` as a control; at `p = true` it flips `q`.

* It composes: `skip` is even, a sequence adds the parities, a measurement of any wire keeps a
  parity its two branches share, a gate layer has the parity its matrix has (`ChanPar.skip`,
  `useq`, `meas`, `embedU`); a command that avoids `q` is even (`of_avoids`).  A flip of `q` is
  odd, so a block between two flips of `q` reads `q` as a control when the block does.
* It is a property of the channel (`ChanPar.congr`): it passes through any equality of channels,
  such as the one between a call's lowering and its regrouped body.
* The gates a source run lowers to: a flip is odd on its wire (`chanPar_X`); a rotation about `Z`
  and a controlled phase are even on every wire (`chanPar_Rz`, `chanPar_ctrlRz`); a `CNOT` and a
  Toffoli are even on every wire but their target (`chanPar_CNOT`, `chanPar_CCX`).  Each is read
  off the gate's action on basis states (`proj_of_monomial`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open Matrix

variable {dim : Nat}

/-- **The channel moves the basis projectors of `q` through**, on either side, flipping the bit
when `p` holds. -/
def ChanPar (q : Nat) (p : Bool) (C : BaseCom dim) : Prop :=
  ∀ (b : Bool) (ρ : DensityMat dim),
    c_eval C (BaseUCom.proj q dim b * ρ) = BaseUCom.proj q dim (xor b p) * c_eval C ρ ∧
      c_eval C (ρ * BaseUCom.proj q dim b) = c_eval C ρ * BaseUCom.proj q dim (xor b p)

namespace ChanPar

variable {q : Nat}

theorem skip : ChanPar q false (Com.cskip : BaseCom dim) := fun b ρ ↦ by
  rw [Bool.xor_false]
  exact ⟨rfl, rfl⟩

/-- A sequence adds the parities. -/
theorem useq {p₁ p₂ : Bool} {C₁ C₂ : BaseCom dim} (h₁ : ChanPar q p₁ C₁)
    (h₂ : ChanPar q p₂ C₂) : ChanPar q (xor p₁ p₂) (Com.useq C₁ C₂) := fun b ρ ↦ by
  simp only [c_eval_useq]
  rw [(h₁ b ρ).1, (h₁ b ρ).2, (h₂ _ _).1, (h₂ _ _).2, Bool.xor_assoc]
  exact ⟨rfl, rfl⟩

/-- A sequence of even commands is even. -/
theorem useq_even {C₁ C₂ : BaseCom dim} (h₁ : ChanPar q false C₁) (h₂ : ChanPar q false C₂) :
    ChanPar q false (Com.useq C₁ C₂) :=
  (useq h₁ h₂ : ChanPar q (xor false false) (Com.useq C₁ C₂))

/-- The property is the channel's. -/
theorem congr {p : Bool} {A B : BaseCom dim} (h : ∀ ρ, c_eval A ρ = c_eval B ρ)
    (hb : ChanPar q p B) : ChanPar q p A := fun b ρ ↦ by
  simp only [h]
  exact hb b ρ

/-- A gate layer whose matrix moves the projectors through. -/
theorem embedU {p : Bool} {u : BaseUCom dim}
    (hu : ∀ b, uc_eval u * BaseUCom.proj q dim b = BaseUCom.proj q dim (xor b p) * uc_eval u) :
    ChanPar q p (Com.embedU u) := fun b ρ ↦ by
  have h2 : BaseUCom.proj q dim b * (uc_eval u)ᴴ =
      (uc_eval u)ᴴ * BaseUCom.proj q dim (xor b p) := by
    have h := congrArg Matrix.conjTranspose (hu b)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, BaseUCom.proj_conjTranspose,
      BaseUCom.proj_conjTranspose] at h
    exact h
  constructor
  · show uc_eval u * (BaseUCom.proj q dim b * ρ) * (uc_eval u)ᴴ =
      BaseUCom.proj q dim (xor b p) * (uc_eval u * ρ * (uc_eval u)ᴴ)
    rw [← Matrix.mul_assoc, hu b]
    simp only [Matrix.mul_assoc]
  · show uc_eval u * (ρ * BaseUCom.proj q dim b) * (uc_eval u)ᴴ =
      uc_eval u * ρ * (uc_eval u)ᴴ * BaseUCom.proj q dim (xor b p)
    simp only [Matrix.mul_assoc]
    rw [h2]

/-- A measurement of any wire, the wire itself included, keeps the parity its branches share. -/
theorem meas {p : Bool} (n : Nat) {C₁ C₂ : BaseCom dim} (h₁ : ChanPar q p C₁)
    (h₂ : ChanPar q p C₂) : ChanPar q p (Com.meas n C₁ C₂) := fun b ρ ↦ by
  have hl : ∀ c, BaseUCom.proj n dim c * (BaseUCom.proj q dim b * ρ) * (BaseUCom.proj n dim c)ᴴ =
      BaseUCom.proj q dim b * (BaseUCom.proj n dim c * ρ * (BaseUCom.proj n dim c)ᴴ) := fun c ↦ by
    rw [← Matrix.mul_assoc, proj_comm_proj dim n q c b]
    simp only [Matrix.mul_assoc]
  have hr : ∀ c, BaseUCom.proj n dim c * (ρ * BaseUCom.proj q dim b) * (BaseUCom.proj n dim c)ᴴ =
      BaseUCom.proj n dim c * ρ * (BaseUCom.proj n dim c)ᴴ * BaseUCom.proj q dim b := fun c ↦ by
    rw [BaseUCom.proj_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [proj_comm_proj dim q n b c]
  constructor
  · show c_eval C₁ _ + c_eval C₂ _ = _ * (c_eval C₁ _ + c_eval C₂ _)
    rw [hl true, hl false, (h₁ b _).1, (h₂ b _).1, Matrix.mul_add]
  · show c_eval C₁ _ + c_eval C₂ _ = (c_eval C₁ _ + c_eval C₂ _) * _
    rw [hr true, hr false, (h₁ b _).2, (h₂ b _).2, Matrix.add_mul]

/-- A command that avoids the wire is even on it. -/
theorem of_avoids {C : BaseCom dim} (h : ComAvoids q C) : ChanPar q false C := by
  induction h with
  | cskip => exact skip
  | embedU u hu =>
      refine embedU fun b ↦ ?_
      rw [Bool.xor_false]
      exact PadComm.uc_eval hu (BaseUCom.bool_to_matrix b)
  | useq _ _ ih₁ ih₂ => exact ih₁.useq_even ih₂
  | meas n _ _ _ ih₁ ih₂ => exact ih₁.meas n ih₂

/-- Trips that are each even, in sequence. -/
theorem foldl (X : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (c0 : BaseCom dim), ChanPar q false c0 →
      (∀ k ∈ ks, ChanPar q false (X k)) →
      ChanPar q false (ks.foldl (fun acc k ↦ Com.useq acc (X k)) c0)
  | [], _, h0, _ => h0
  | k :: ks, c0, h0, h =>
      foldl X ks (Com.useq c0 (X k)) (h0.useq_even (h k (List.mem_cons_self ..)))
        (fun j hj ↦ h j (List.mem_cons_of_mem k hj))

theorem foldr (X : Nat → BaseCom dim) :
    ∀ (ks : List Nat), (∀ k ∈ ks, ChanPar q false (X k)) →
      ChanPar q false (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
  | [], _ => skip
  | k :: ks, h => (h k (List.mem_cons_self ..)).useq_even
      (foldr X ks (fun j hj ↦ h j (List.mem_cons_of_mem k hj)))

end ChanPar

/-! ## Gates, by their action on basis states -/

/-- **A matrix that sends each basis state to a multiple of a basis state, flipping the bit `q`
exactly when `p` holds, moves the projectors of `q` through with that flip.** -/
theorem proj_of_monomial {q : Nat} (hq : q < dim) (U : Square dim) (p : Bool)
    (c : (Nat → Bool) → ℂ) (π : (Nat → Bool) → Nat → Bool)
    (hU : ∀ f, U * f_to_vec dim f = c f • f_to_vec dim (π f))
    (hπ : ∀ f, π f q = xor (f q) p) (b : Bool) :
    U * BaseUCom.proj q dim b = BaseUCom.proj q dim (xor b p) * U := by
  apply matrix_eq_of_f_to_vec
  intro f
  rw [Matrix.mul_assoc, f_to_vec_proj dim q hq b f, Matrix.mul_smul, hU, Matrix.mul_assoc, hU,
    Matrix.mul_smul, f_to_vec_proj dim q hq _ (π f), hπ]
  by_cases h : f q = b
  · subst h
    simp
  · have h' : ¬ xor (f q) p = xor b p := fun e ↦ h (by
      cases hf : f q <;> cases hb : b <;> cases p <;> simp_all)
    simp [h, h']

variable {q : Nat}

/-- A flip is odd on its wire and even on every other. -/
theorem chanPar_X (hq : q < dim) (w : Nat) (hw : w < dim) :
    ChanPar q (decide (w = q)) (Com.embedU (BaseUCom.X w) : BaseCom dim) :=
  ChanPar.embedU (proj_of_monomial hq _ _ (fun _ ↦ 1) (fun f ↦ update f w (!f w))
    (fun f ↦ by rw [one_smul]; exact f_to_vec_X_uc_eval dim w hw f)
    (fun f ↦ by
      by_cases h : w = q
      · subst h
        simp [update]
      · have h' : ¬ q = w := fun e ↦ h e.symm
        simp [update, h, h']))

/-- A rotation about `Z` is even on every wire. -/
theorem chanPar_Rz (hq : q < dim) (θ : ℝ) (w : Nat) (hw : w < dim) :
    ChanPar q false (Com.embedU (BaseUCom.Rz θ w) : BaseCom dim) :=
  ChanPar.embedU (proj_of_monomial hq _ _ _ (fun f ↦ f)
    (fun f ↦ f_to_vec_Rz_uc_eval dim w hw θ f) (fun f ↦ by rw [Bool.xor_false]))

/-- A `CNOT` is even on every wire but its target. -/
theorem chanPar_CNOT (hq : q < dim) (a t : Nat) (ha : a < dim) (ht : t < dim) (hat : a ≠ t)
    (htq : t ≠ q) : ChanPar q false (Com.embedU (BaseUCom.CNOT a t) : BaseCom dim) :=
  ChanPar.embedU (proj_of_monomial hq _ _ (fun _ ↦ 1)
    (fun f ↦ update f t (xor (f t) (f a)))
    (fun f ↦ by rw [one_smul]; exact f_to_vec_CNOT_proved dim a t f ha ht hat)
    (fun f ↦ by
      have h' : ¬ q = t := fun e ↦ htq e.symm
      simp [update, h']))

/-- A Toffoli is even on every wire but its target. -/
theorem chanPar_CCX (hq : q < dim) (a b t : Nat) (ha : a < dim) (hb : b < dim) (ht : t < dim)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (htq : t ≠ q) :
    ChanPar q false
      (Com.embedU (FormalRV.Arithmetic.Gate.toUCom dim (Gate.CCX a b t)) : BaseCom dim) := by
  rw [FormalRV.Arithmetic.Gate.toUCom_CCX]
  exact ChanPar.embedU (proj_of_monomial hq _ _ (fun _ ↦ 1)
    (fun f ↦ update f t (xor (f t) (f a && f b)))
    (fun f ↦ by rw [one_smul]; exact f_to_vec_CCX dim a b t f ha hb ht hab hat hbt)
    (fun f ↦ by
      have h' : ¬ q = t := fun e ↦ htq e.symm
      simp [update, h']))

/-- A controlled phase is even on every wire. -/
theorem chanPar_ctrlRz (hq : q < dim) (a t : Nat) (ha : a < dim) (ht : t < dim) (hat : a ≠ t)
    (lam : ℝ) :
    ChanPar q false (Com.embedU (BaseUCom.controlled_Rz a t lam) : BaseCom dim) :=
  ChanPar.embedU (proj_of_monomial hq _ _ _ (fun f ↦ f)
    (fun f ↦ FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim a t ha ht hat lam f)
    (fun f ↦ by rw [Bool.xor_false]))

#verify_clean ChanPar.useq
#verify_clean ChanPar.useq_even
#verify_clean ChanPar.embedU
#verify_clean ChanPar.meas
#verify_clean ChanPar.of_avoids
#verify_clean proj_of_monomial
#verify_clean chanPar_X
#verify_clean chanPar_Rz
#verify_clean chanPar_CNOT
#verify_clean chanPar_CCX
#verify_clean chanPar_ctrlRz

end FormalRV.QParamSpec.Hoare
