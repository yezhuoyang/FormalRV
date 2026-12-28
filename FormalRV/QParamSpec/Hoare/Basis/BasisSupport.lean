import FormalRV.QParamSpec.Hoare.Basis.BasisOutcome
import FormalRV.QParamSpec.Hoare.PairSupport

/-!
# Fixed cell postconditions from basis rows

This module proves that fixed cell postconditions follow from all admitted basis rows of a completely
positive channel: `krausList_support_of_basis_support` gives the Kraus-level statement and
`triple_of_basis_support` the Hoare triple. This proves support only, not preservation of relative
phases.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open scoped Classical ComplexOrder
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.Shor.ProgramAdapters.CircPairRail

private theorem trace_kraus_nonneg {dim : Nat} (ks : List (Square dim))
    {Q : Square dim} (hQ : Q.PosSemidef) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    0 ≤ Matrix.trace (Q * krausApply ks (v * vᴴ)) := by
  induction ks with
  | nil => simp [krausApply_nil]
  | cons K ks ih =>
    rw [krausApply_cons, Matrix.mul_add, Matrix.trace_add]
    refine add_nonneg ?_ ih
    have h := hQ.dotProduct_mulVec_nonneg (fun i ↦ (K * v) i 0)
    rw [← trace_mul_outer_eq_dotProduct] at h
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using! h

/-- Each Kraus branch maps the admitted input vector into the required cell subspace. -/
theorem krausList_support_of_basis_support {dim : Nat} (C : BaseCom dim)
    (M : List (Nat × Bool)) (f : Nat → Bool)
    (h : satCells dim M (c_eval C (outerOf dim f f))) :
    ∀ K ∈ krausList C, cellsProj dim M * (K * f_to_vec dim f) = K * f_to_vec dim f := by
  let Y := cellsProj dim M
  let v := f_to_vec dim f
  have hYH : Yᴴ = Y := cellsProj_conjTranspose dim M
  have hYI : Y * Y = Y := cellsProj_mul_self dim M
  have hQ : (1 - Y).PosSemidef := posSemidef_one_sub_proj hYH hYI
  change Y * c_eval C (v * vᴴ) * Yᴴ = c_eval C (v * vᴴ) at h
  have ht : Matrix.trace ((1 - Y) * krausApply (krausList C) (v * vᴴ)) = 0 := by
    rw [← c_eval_eq_krausApply, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      trace_proj_mul_of_fixed hYI h, sub_self]
  suffices ∀ ks : List (Square dim),
      Matrix.trace ((1 - Y) * krausApply ks (v * vᴴ)) = 0 →
      ∀ K ∈ ks, Y * (K * v) = K * v from this _ ht
  intro ks
  induction ks with
  | nil => simp
  | cons A ks ih =>
    intro hz K hK
    rw [krausApply_cons, Matrix.mul_add, Matrix.trace_add] at hz
    have hA : 0 ≤ Matrix.trace ((1 - Y) * (A * (v * vᴴ) * Aᴴ)) := by
      have hn := trace_kraus_nonneg [A] hQ v
      simpa only [krausApply_cons, krausApply_nil, add_zero] using! hn
    have hh := (add_eq_zero_iff_of_nonneg hA (trace_kraus_nonneg ks hQ v)).mp hz
    rcases List.mem_cons.mp hK with rfl | hK
    · have ha := mul_col_eq_zero_of_trace_eq_zero hQ (K * v)
        (by simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using! hh.1)
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at ha
      exact ha.symm
    · exact ih hh.2 K hK

/-- Universal fixed-cell support from all admitted basis rows. The Kraus argument
controls off-diagonal terms, including correlations with arbitrary spectator wires. -/
theorem triple_of_basis_support {dim : Nat} (C : BaseCom dim)
    (L M : List (Nat × Bool)) (hL : ∀ p ∈ L, p.1 < dim)
    (hrow : ∀ f : Nat → Bool, (∀ p ∈ L, f p.1 = p.2) →
      satCells dim M (c_eval C (outerOf dim f f))) :
    Triple (satCells dim L) C (satCells dim M) := by
  apply triple_of_pair_support C L M hL
  intro f g hf hg
  have hF := krausList_support_of_basis_support C M f (hrow f hf)
  have hG := krausList_support_of_basis_support C M g (hrow g hg)
  rw [c_eval_eq_krausApply]
  change satCells dim M (krausApply (krausList C) (f_to_vec dim f * (f_to_vec dim g)ᴴ))
  generalize krausList C = ks at hF hG ⊢
  induction ks with
  | nil => simp [krausApply_nil, satCells]
  | cons K ks ih =>
    rw [krausApply_cons]
    have ht := ih (fun A hA ↦ hF A (List.mem_cons_of_mem K hA))
      (fun A hA ↦ hG A (List.mem_cons_of_mem K hA))
    have hf' := hF K List.mem_cons_self
    have hg' := congrArg Matrix.conjTranspose (hG K List.mem_cons_self)
    simp only [Matrix.conjTranspose_mul] at hg'
    unfold satCells at ht ⊢
    rw [Matrix.mul_add, Matrix.add_mul, ht]
    refine congrArg₂ (· + ·) ?_ rfl
    calc
      _ = (cellsProj dim M * (K * f_to_vec dim f)) *
          (((f_to_vec dim g)ᴴ * Kᴴ) * (cellsProj dim M)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = K * (f_to_vec dim f * (f_to_vec dim g)ᴴ) * Kᴴ := by
        rw [hf', hg']
        simp only [Matrix.mul_assoc]

#verify_clean krausList_support_of_basis_support
#verify_clean triple_of_basis_support

end FormalRV.QParamSpec.Hoare
