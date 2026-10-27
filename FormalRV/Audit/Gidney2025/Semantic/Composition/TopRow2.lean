import FormalRV.Audit.Gidney2025.Semantic.Composition.TopRow

/-!
# Clean input of the top row

This module proves `clean_input`: a state the `assumes {{ |0⟩_q[0, dim) }}` writer stabilises is its zero
entry times the all-zero projector. `zero_index_iff` shows that a basis index reads zero on every wire
exactly when it is the zero index, and `outer_zero_apply` gives the all-zero projector's entries.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.TopFramed

open scoped BigOperators ComplexOrder Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)

theorem funbool_false (n : Nat) : funbool_to_nat n (fun _ ↦ false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [funbool_to_nat, ih]

/-- a basis index reads zero on every wire exactly when it is the zero index -/
theorem zero_index_iff (dim : Nat) (i : Fin (2 ^ dim)) :
    (∀ p ∈ (List.range dim).zipIdx, nat_to_funbool dim i.val p.1 = false) ↔ i.val = 0 := by
  constructor
  · intro h
    have hall : ∀ w, w < dim → nat_to_funbool dim i.val w = false := by
      intro w hw
      apply h (w, w)
      rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_range hw]
    have e := funbool_to_nat_congr dim _ _ hall
    rwa [funbool_to_nat_nat_to_funbool dim i.val i.isLt, funbool_false] at e
  · intro h p hp
    have hp1 : p.1 < dim := by
      have := List.fst_mem_of_mem_zipIdx hp
      exact List.mem_range.mp this
    have e : funbool_to_nat dim (nat_to_funbool dim i.val) =
        funbool_to_nat dim (fun _ ↦ false) := by
      rw [funbool_to_nat_nat_to_funbool dim i.val i.isLt, funbool_false, h]
    exact FormalRV.Examples.Lookup.RealiserGeneric.funbool_to_nat_inj_below dim _ _ e p.1 hp1

/-- the all-zero projector's entries -/
theorem outer_zero_apply (dim : Nat) (i j : Fin (2 ^ dim)) :
    outerOf dim (fun _ ↦ false) (fun _ ↦ false) i j =
      if i.val = 0 ∧ j.val = 0 then 1 else 0 := by
  unfold outerOf
  rw [Matrix.mul_apply]
  simp only [Finset.univ_unique, Finset.sum_singleton, conjTranspose_apply, f_to_vec_apply,
    funbool_false]
  split_ifs <;> simp_all

/-- a state the clean-register writer stabilises is its zero entry times the zero projector -/
theorem clean_input (dim : Nat) (ρ : DensityMat dim)
    (h : bandProj dim (List.range dim) (fun _ ↦ false) * ρ *
      (bandProj dim (List.range dim) (fun _ ↦ false))ᴴ = ρ) :
    ρ = ρ ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.two_pow_pos _⟩ •
      outerOf dim (fun _ ↦ false) (fun _ ↦ false) := by
  rw [FormalRV.QParamSpec.BasisReadoutEvent.bandProj_eq_diagonal dim _ _
    (fun w hw ↦ List.mem_range.mp hw)] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  rw [Matrix.smul_apply, outer_zero_apply, smul_eq_mul]
  simp only [zero_index_iff, Pi.star_apply] at hij
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · have e1 : i = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hi
    have e2 : j = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext hj
    subst e1; subst e2
    simp
  · rw [if_neg (fun h' ↦ hj h'.2), mul_zero, ← hij, if_neg hj]; simp
  · rw [if_neg (fun h' ↦ hi h'.1), mul_zero, ← hij, if_neg hi]; simp
  · rw [if_neg (fun h' ↦ hi h'.1), mul_zero, ← hij, if_neg hi]; simp

end FormalRV.Audit.Gidney2025.TopFramed
