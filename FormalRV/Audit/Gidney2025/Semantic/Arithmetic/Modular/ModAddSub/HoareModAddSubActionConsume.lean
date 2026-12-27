import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubConsume

/-!
# Placed subtraction row in label-action notation

This module consumes the placed subtraction row in the caller's label-action notation: `output_action`,
`row_on_action`, `row_on_action_pair`, `row_on_supported` and `row_on_cells`. Only the promised retained
marginal is used; no scratch distribution is inferred and the lowered arithmetic channel is not invoked.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddSubActionConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareModAddSubCoherent (LayoutAt Values labIn labOut)
open HoareModAddSubConsume (canonical familyLabel)
open HoareAddNoCarryLabels (addAct final_read final_target_sum final_carry final_rest)
open ResourceProof (gDefs)

theorem output_action (dim off bits cb : Nat) (f : Nat → Bool) (hw : 1 ≤ bits)
    (hc : ∀ i < bits + 1, f (off + (3 * i + 2)) = false)
    (hr : ∀ i < bits, f (cb + i) = false) (q : Nat) (hq : q < dim) :
    familyLabel false off bits cb (canonical dim off bits f) q =
      addAct off (bits - 1) f q := by
  have clean : ∀ i, i ≤ (bits - 1) + 1 → f (off + 3 * i + 2) = false := by
    intro i hi
    simpa only [Nat.add_assoc] using! hc i (by omega)
  change labOut off (bits + 1) cb (bitWord f dim)
    (bitWord (fun i ↦ f (off + 3 * i)) (bits + 1))
    (bitWord (fun i ↦ f (off + (3 * i + 1))) (bits + 1)) q = _
  by_cases hd : off ≤ q ∧ q < off + 3 * (bits + 1)
  · rcases (show (q - off) % 3 = 0 ∨ (q - off) % 3 = 1 ∨ (q - off) % 3 = 2 by omega)
      with h0 | h1 | h2
    · obtain ⟨i, hi, rfl⟩ : ∃ i < bits + 1, q = off + 3 * i :=
        ⟨(q - off) / 3, by omega, by omega⟩
      rw [HoareModAddSubCoherent.labOut_rail0 _ bits _ _ _ _ i hi,
        final_read off (bits - 1) f clean i (by omega), testBit_bitWord _ _ _ hi]
    · obtain ⟨i, hi, rfl⟩ : ∃ i < bits + 1, q = off + (3 * i + 1) :=
        ⟨(q - off) / 3, by omega, by omega⟩
      rw [HoareModAddSubCoherent.labOut_rail1 _ bits _ _ _ _ i hi]
      have ht := final_target_sum off (bits - 1) f clean
        (bitWord (fun j ↦ f (off + 3 * j)) (bits + 1))
        (bitWord (fun j ↦ f (off + (3 * j + 1))) (bits + 1))
        (fun j hj ↦ (testBit_bitWord (fun u ↦ f (off + 3 * u))
          (bits + 1) j (by omega)).symm)
        (fun j hj ↦ by
          simpa only [Nat.add_assoc] using! (testBit_bitWord
            (fun u ↦ f (off + (3 * u + 1))) (bits + 1) j (by omega)).symm)
        i (by omega)
      simpa only [Nat.add_assoc, Nat.testBit_mod_two_pow, hi, decide_true,
        Bool.true_and] using! ht.symm
    · obtain ⟨i, hi, rfl⟩ : ∃ i < bits + 1, q = off + (3 * i + 2) :=
        ⟨(q - off) / 3, by omega, by omega⟩
      rw [HoareModAddSubCoherent.labOut_rail2 _ bits _ _ _ _ i hi]
      simpa only [Nat.add_assoc] using! (final_carry off (bits - 1) f clean i (by omega)).symm
  rw [final_rest off (bits - 1) f clean q (fun i hi ↦ by omega)]
  unfold labOut labIn
  rw [ite_eq_right hd]
  by_cases hm : cb ≤ q ∧ q < cb + ((bits + 1) - 1)
  · rw [ite_eq_left hm]
    obtain ⟨i, hi, rfl⟩ : ∃ i < bits, q = cb + i := ⟨q - cb, by omega, by omega⟩
    exact (hr i hi).symm
  · rw [ite_eq_right hm, testBit_bitWord f dim q hq]

theorem row_on_action (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → Nat → Bool)
    (hc : ∀ i ∈ S, ∀ j < bits + 1, f i (off + (3 * j + 2)) = false)
    (hr : ∀ i ∈ S, ∀ j < bits, f i (cb + j) = false)
    (rs : List Nat) (hcover : ∀ q, cb ≤ q → q < cb + bits → q ∈ rs) (C : BaseCom dim)
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc dim C)) :
    forgetRest dim rs (c_eval C (superOf dim S a f)) =
      forgetRest dim rs (superOf dim S a (fun i ↦ addAct off (bits - 1) (f i))) := by
  rw [HoareModAddSubConsume.row_on_superposition F c dim off bits cb hv h
    S a f hc hr rs hcover C row]
  apply congrArg (forgetRest dim rs)
  exact HoareCascadeConsume.superOf_congr_on dim S a _ _
    (fun i hi q hq ↦ output_action dim off bits cb (f i) h.width (hc i hi) (hr i hi) q hq)

#verify_clean output_action
#verify_clean row_on_action

open Matrix
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open scoped BigOperators Classical

theorem row_on_action_pair (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb)
    (f g : Nat → Bool)
    (hcf : ∀ j < bits + 1, f (off + (3 * j + 2)) = false)
    (hcg : ∀ j < bits + 1, g (off + (3 * j + 2)) = false)
    (hrf : ∀ j < bits, f (cb + j) = false)
    (hrg : ∀ j < bits, g (cb + j) = false)
    (rs : List Nat) (hcover : ∀ q, cb ≤ q → q < cb + bits → q ∈ rs) (C : BaseCom dim)
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc dim C)) :
    forgetRest dim rs (c_eval C (outerOf dim f g)) =
      forgetRest dim rs (outerOf dim (addAct off (bits - 1) f) (addAct off (bits - 1) g)) := by
  let lab : Bool → Nat → Bool := fun b ↦ if b then g else f
  let ik : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ b : Bool, (LinearMap.proj b).smulRight (f_to_vec dim (lab b))
  let ok : (Bool → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ b : Bool, (LinearMap.proj b).smulRight (f_to_vec dim (addAct off (bits - 1) (lab b)))
  have hr (a : Bool → ℂ) : forgetRest dim rs (c_eval C (ik a * (ik a)ᴴ)) =
      forgetRest dim rs (ok a * (ok a)ᴴ) := by
    have step := row_on_action F c dim off bits cb hv h Finset.univ a lab
      (fun b _ ↦ by cases b <;> simp only [lab, Bool.false_eq_true, ite_false, ite_true]
                    <;> assumption)
      (fun b _ ↦ by cases b <;> simp only [lab, Bool.false_eq_true, ite_false, ite_true]
                    <;> assumption) rs hcover C row
    simpa only [superOf_eq_ket, ik, ok, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply] using! step
  have hp := marginal_pair_of_pure_family C rs ik ok hr (Pi.single false 1) (Pi.single true 1)
  simpa [ik, ok, lab, outerOf] using! hp

#verify_clean row_on_action_pair

theorem row_on_supported (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb)
    (rho : DensityMat dim)
    (hs : ∀ i j : Fin (2 ^ dim), rho i j ≠ 0 →
      ((∀ k < bits + 1, labelOf dim i (off + (3 * k + 2)) = false) ∧
        (∀ k < bits, labelOf dim i (cb + k) = false)) ∧
      ((∀ k < bits + 1, labelOf dim j (off + (3 * k + 2)) = false) ∧
        (∀ k < bits, labelOf dim j (cb + k) = false)))
    (rs : List Nat) (hcover : ∀ q, cb ≤ q → q < cb + bits → q ∈ rs) (C : BaseCom dim)
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc dim C)) :
    forgetRest dim rs (c_eval C rho) =
      forgetRest dim rs (∑ i : Fin (2 ^ dim), ∑ j : Fin (2 ^ dim), rho i j •
        outerOf dim (addAct off (bits - 1) (labelOf dim i))
          (addAct off (bits - 1) (labelOf dim j))) := by
  calc
    _ = ∑ i : Fin (2 ^ dim), ∑ j : Fin (2 ^ dim),
        rho i j • forgetRest dim rs (c_eval C (outerOf dim (labelOf dim i) (labelOf dim j))) := by
      conv_lhs => rw [expand_outerOf dim rho]
      simp only [forgetRest, c_eval_finset_sum, c_eval_smul]
    _ = ∑ i : Fin (2 ^ dim), ∑ j : Fin (2 ^ dim), rho i j •
        forgetRest dim rs (outerOf dim (addAct off (bits - 1) (labelOf dim i))
          (addAct off (bits - 1) (labelOf dim j))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : rho i j = 0
      · simp only [hij, zero_smul]
      · have hi := hs i j hij
        rw [row_on_action_pair F c dim off bits cb hv h _ _
          hi.1.1 hi.2.1 hi.1.2 hi.2.2 rs hcover C row]
    _ = _ := by simp only [forgetRest, c_eval_finset_sum, c_eval_smul]

#verify_clean row_on_supported

section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open HoareModAddSubCoherent (Values LayoutAt)
open HoareAddNoCarryLabels (addAct)
open ResourceProof (gDefs)
open scoped ComplexOrder

/-- Derive cell postconditions from the parsed subtraction row and its label consequence. -/
theorem row_on_cells (F : Nat) (c : Ctx) (dim off bits cb : Nat)
    (hv : Values c dim off bits cb) (h : LayoutAt dim off bits cb)
    (L M : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim) (hM : ∀ p ∈ M, p.1 < dim)
    (hcarry : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ k < bits + 1, f (off + (3 * k + 2)) = false)
    (hrecords : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ k < bits, f (cb + k) = false)
    (houtput : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      ∀ p ∈ M, addAct off (bits - 1) f p.1 = p.2)
    (rs : List Nat) (hcover : ∀ q, cb ≤ q → q < cb + bits → q ∈ rs)
    (hrs : ∀ q ∈ rs, q < dim) (hdis : ∀ p ∈ M, ∀ q ∈ rs, p.1 ≠ q) (C : BaseCom dim)
    (row : underBinders gDefs F HoareModAddSubCoherent.row.binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc dim C)) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_basis_support C L M hL
  intro f hf
  have he := row_on_action_pair F c dim off bits cb hv h f f
    (hcarry f hf) (hcarry f hf) (hrecords f hf) (hrecords f hf) rs hcover C row
  apply satCells_of_forgetRest M rs hM hrs hdis _
    (c_eval_psd_preserving C _ (Matrix.posSemidef_self_mul_conjTranspose _))
  change satCells dim M (forgetRest dim rs (c_eval C (outerOf dim f f)))
  rw [he]
  exact satCells_forgetRest M rs hdis _
    (satCells_outerOf M hM _ _ (houtput f hf) (houtput f hf))

#verify_clean row_on_cells

end

end FormalRV.Audit.Gidney2025.HoareModAddSubActionConsume
