import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Controls

/-!
# Reading a wire as a control, as a property of the channel

`ReadsAsControl q C` (`Blocks/Controls`) is about the Kraus operators of `C` as its syntax lists
them.  A command a source lowers to is known as a channel only: a call lowers to its regrouped
body up to channel equality.  This module states the property of the channel and proves it is
the same property.

`ChanPar q p C`: the channel moves the basis projectors of the wire `q` through, on either side,
flipping the bit when `p` holds,

    c_eval C (P_b · ρ) = P_{b ⊕ p} · c_eval C ρ        c_eval C (ρ · P_b) = c_eval C ρ · P_{b ⊕ p}.

* It composes: `skip` is even, a sequence adds the parities, a measurement of any wire keeps a
  parity its two branches share, a gate layer has the parity its matrix has (`ChanPar.skip`,
  `useq`, `meas`, `embedU`).  A flip of `q` is odd, so a block between two flips of `q` reads `q`
  as a control when the block does.
* It is a property of the channel (`ChanPar.congr`).
* `readsAsControl_iff_chan`: at parity even it is `ReadsAsControl`.  From the channel to the
  Kraus operators: for `D_K = K·P − P·K`, the sum `Σ_K D_K·D_Kᴴ` is the channel's defect on the
  identity, which is zero, and a sum of positive matrices is zero only if each is
  (`krausApply_comm`, `krausApply_one_eq_zero`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (krausList krausApply krausApply_nil krausApply_cons
  c_eval_eq_krausApply krausApply_posSemidef proj_comm_proj)
open Matrix
open scoped ComplexOrder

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

end ChanPar

/-! ## The channel form is the Kraus form -/

/-- The commutator defects of a Kraus list with a matrix, summed on the identity. -/
theorem krausApply_comm (ks : List (Square dim)) (P : Square dim) :
    krausApply (ks.map fun K ↦ K * P - P * K) 1 =
      krausApply ks (P * Pᴴ) - krausApply ks P * Pᴴ - P * krausApply ks Pᴴ +
        P * krausApply ks 1 * Pᴴ := by
  induction ks with
  | nil => simp [krausApply_nil]
  | cons K ks ih =>
    rw [List.map_cons]
    simp only [krausApply_cons]
    rw [ih]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_one]
    noncomm_ring

/-- A Kraus list whose sum on the identity is zero consists of zeros. -/
theorem krausApply_one_eq_zero :
    ∀ {ks : List (Square dim)}, krausApply ks 1 = 0 → ∀ K ∈ ks, K = 0
  | [], _, K, hK => absurd hK List.not_mem_nil
  | K₀ :: ks, h, K, hK => by
      rw [krausApply_cons, Matrix.mul_one] at h
      have h1 : (K₀ * K₀ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose K₀
      have h2 : (krausApply ks 1).PosSemidef := krausApply_posSemidef ks Matrix.PosSemidef.one
      have ht : (K₀ * K₀ᴴ).trace + (krausApply ks 1).trace = 0 := by
        rw [← Matrix.trace_add, h, Matrix.trace_zero]
      have z1 : (K₀ * K₀ᴴ).trace = 0 := by
        refine le_antisymm ?_ h1.trace_nonneg
        rw [eq_neg_of_add_eq_zero_left ht]
        exact neg_nonpos.mpr h2.trace_nonneg
      have hK0 : K₀ = 0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp z1
      have hrest : krausApply ks 1 = 0 := by
        rw [hK0] at h
        simpa using h
      rcases List.mem_cons.mp hK with rfl | hK
      · exact hK0
      · exact krausApply_one_eq_zero hrest K hK

/-- **A command whose channel commutes with the projectors of `q` reads `q` as a control.** -/
theorem readsAsControl_of_chan {q : Nat} {C : BaseCom dim} (h : ChanPar q false C) :
    ReadsAsControl q C := by
  intro K hK b
  have hPh := BaseUCom.proj_conjTranspose q dim b
  have e1 : ∀ ρ, krausApply (krausList C) (BaseUCom.proj q dim b * ρ) =
      BaseUCom.proj q dim b * krausApply (krausList C) ρ := fun ρ ↦ by
    have h' := (h b ρ).1
    rwa [Bool.xor_false, c_eval_eq_krausApply, c_eval_eq_krausApply] at h'
  have e2 : ∀ ρ, krausApply (krausList C) (ρ * BaseUCom.proj q dim b) =
      krausApply (krausList C) ρ * BaseUCom.proj q dim b := fun ρ ↦ by
    have h' := (h b ρ).2
    rwa [Bool.xor_false, c_eval_eq_krausApply, c_eval_eq_krausApply] at h'
  have a3 : krausApply (krausList C) (BaseUCom.proj q dim b) =
      BaseUCom.proj q dim b * krausApply (krausList C) 1 := by
    have h' := e1 1
    rwa [Matrix.mul_one] at h'
  have hz : krausApply ((krausList C).map fun K ↦
      K * BaseUCom.proj q dim b - BaseUCom.proj q dim b * K) 1 = 0 := by
    rw [krausApply_comm, hPh, e1 (BaseUCom.proj q dim b), ← a3]
    abel
  exact sub_eq_zero.mp
    (krausApply_one_eq_zero hz _ (List.mem_map.mpr ⟨K, hK, rfl⟩))

/-- A command that reads `q` as a control has a channel that commutes with its projectors. -/
theorem chan_of_readsAsControl {q : Nat} {C : BaseCom dim} (h : ReadsAsControl q C) :
    ChanPar q false C := by
  have key : ∀ (ks : List (Square dim)) (P : Square dim), (∀ K ∈ ks, K * P = P * K) → Pᴴ = P →
      ∀ ρ, krausApply ks (P * ρ) = P * krausApply ks ρ ∧
        krausApply ks (ρ * P) = krausApply ks ρ * P := by
    intro ks P hks hP ρ
    induction ks with
    | nil => simp [krausApply_nil]
    | cons K ks ih =>
      have hK := hks K List.mem_cons_self
      have hKh : P * Kᴴ = Kᴴ * P := by
        have h' := congrArg Matrix.conjTranspose hK
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP] at h'
      obtain ⟨i1, i2⟩ := ih fun K' hK' ↦ hks K' (List.mem_cons_of_mem _ hK')
      simp only [krausApply_cons]
      rw [i1, i2, Matrix.mul_add, Matrix.add_mul]
      constructor
      · rw [← Matrix.mul_assoc K, hK]
        simp only [Matrix.mul_assoc]
      · simp only [Matrix.mul_assoc]
        rw [hKh]
  intro b ρ
  rw [Bool.xor_false, c_eval_eq_krausApply, c_eval_eq_krausApply, c_eval_eq_krausApply]
  exact key _ _ (fun K hK ↦ h K hK b) (BaseUCom.proj_conjTranspose q dim b) ρ

/-- **Reading a wire as a control is a property of the channel.** -/
theorem readsAsControl_iff_chan {q : Nat} {C : BaseCom dim} :
    ReadsAsControl q C ↔ ChanPar q false C :=
  ⟨chan_of_readsAsControl, readsAsControl_of_chan⟩

/-- Commands with the same channel read the same wires as controls. -/
theorem ReadsAsControl.congr {q : Nat} {A B : BaseCom dim} (h : ∀ ρ, c_eval A ρ = c_eval B ρ)
    (hb : ReadsAsControl q B) : ReadsAsControl q A :=
  readsAsControl_of_chan ((chan_of_readsAsControl hb).congr h)

#verify_clean ChanPar.useq
#verify_clean ChanPar.embedU
#verify_clean ChanPar.meas
#verify_clean krausApply_comm
#verify_clean krausApply_one_eq_zero
#verify_clean readsAsControl_of_chan
#verify_clean chan_of_readsAsControl
#verify_clean readsAsControl_iff_chan
#verify_clean ReadsAsControl.congr

end FormalRV.Audit.Shared.Semiclassical
