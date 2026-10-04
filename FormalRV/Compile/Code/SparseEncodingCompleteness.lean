import FormalRV.Compile.Code.FastEncodingCompleteness
import Mathlib.Algebra.BigOperators.Fin

/-! Check projector equality only at explicitly stored sparse destinations. -/

namespace FormalRV.Compile.SparseEncodingCompleteness

open FormalRV.QParamQEC.Syntax
open ExactCodeEncoder EncodingCompleteness FastEncodingCompleteness
open scoped Matrix BigOperators

local notation "GI" => GaussianInt

def stored {P : Type*} (xs : Sparse P) : List P := xs.map Prod.fst

theorem values_zero {P : Type*} [DecidableEq P] (xs : Sparse P) (i : P)
    (h : i ∉ stored xs) : values xs i = 0 := by
  induction xs with
  | nil => rfl
  | cons item xs ih =>
      obtain ⟨j, c⟩ := item
      simp only [stored, List.map_cons, List.mem_cons, not_or] at h
      simp [values, Ne.symm h.1, ih h.2]

def agrees {P : Type*} [DecidableEq P] (r : GI) (xs : Sparse P) (t : GI) (ys : Sparse P) : Bool :=
  (stored xs ++ stored ys).all fun i ↦ decide (r * values xs i = t * values ys i)

theorem agrees_sound {P : Type*} [DecidableEq P] (r : GI) (xs : Sparse P)
    (t : GI) (ys : Sparse P) (h : agrees r xs t ys = true) :
    r • values xs = t • values ys := by
  funext i
  by_cases hi : i ∈ stored xs ++ stored ys
  · exact of_decide_eq_true (List.all_eq_true.mp h i hi)
  · have hx : i ∉ stored xs := fun hm ↦ hi (List.mem_append_left _ hm)
    have hy : i ∉ stored ys := fun hm ↦ hi (List.mem_append_right _ hm)
    simp only [Pi.smul_apply, smul_eq_mul, values_zero xs i hx, values_zero ys i hy, mul_zero]

theorem values_append {P : Type*} [DecidableEq P] (xs ys : Sparse P) :
    values (xs ++ ys) = values xs + values ys := by
  induction xs with
  | nil => simp [values]
  | cons item xs ih =>
      obtain ⟨j, c⟩ := item
      simp only [List.cons_append, values, ih, add_assoc]

theorem values_flatMap {A P : Type*} [DecidableEq P] (xs : List A) (f : A → Sparse P) :
    values (xs.flatMap f) = (xs.map fun a ↦ values (f a)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, values_append, ih, List.map_cons, List.sum_cons]

theorem values_finFlatMap {P : Type*} [DecidableEq P] (n : Nat) (f : Fin n → Sparse P) :
    values ((List.finRange n).flatMap f) = ∑ i, values (f i) := by
  rw [values_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]

theorem values_map {A P : Type*} [DecidableEq P] (xs : List A) (f : A → P × GI) :
    values (xs.map f) = (xs.map fun a ↦ Pi.single (f a).1 (f a).2).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, values, ih, List.sum_cons]

theorem values_finMap {P : Type*} [DecidableEq P] (n : Nat) (f : Fin n → P × GI) :
    values ((List.finRange n).map f) = ∑ i, Pi.single (f i).1 (f i).2 := by
  rw [values_map, ← List.ofFn_eq_map, List.sum_ofFn]

/-- An orbit Gram column contains precisely the orbit of each matching address. -/
def gram (w : ExactCodeEncoder.Witness code) (j : Fin (2 ^ code.n)) : Sparse (Fin (2 ^ code.n)) :=
  (List.finRange w.orbitCount).flatMap fun s ↦
    (List.finRange (2 ^ code.k)).flatMap fun l ↦
      if j = w.address (s, l) then
        (List.finRange w.orbitCount).map fun t ↦ (w.address (t, l), 1)
      else []

theorem gram_correct (w : ExactCodeEncoder.Witness code) (j : Fin (2 ^ code.n)) :
    values (gram w j) = (exactOrbit w.address * (exactOrbit w.address).transpose).col j := by
  funext i
  have hl : values (gram w j) i = ∑ s, ∑ l,
      if j = w.address (s, l) then ∑ t, (if i = w.address (t, l) then (1 : GI) else 0) else 0 := by
    simp only [gram, values_finFlatMap, apply_ite, ite_apply, values_finMap, values, Finset.sum_apply,
      Pi.zero_apply, Pi.single_apply]
  rw [hl]
  simp only [Matrix.col_apply, Matrix.mul_apply, exactOrbit, Matrix.sum_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro s _
  simp [mul_ite]

def check (e : ExactCodeEncoder.Certificate code) : Bool :=
  (List.finRange (2 ^ code.n)).all fun j ↦ agrees (((2 ^ code.stabs.length : Nat) : GI))
    (gram e.witness j) (e.witness.orbitCount : GI) (projector code.n code.stabs j)

theorem check_sound (e : ExactCodeEncoder.Certificate code) (h : check e = true) :
    EncodingCompleteness.check e = true := by
  apply decide_eq_true
  funext i j
  have hj := List.all_eq_true.mp h j (by simp)
  have he := congrFun (agrees_sound _ _ _ _ hj) i
  simpa only [gram_correct, values_projector, Matrix.mulVec_single_one, Matrix.col_apply,
    Pi.smul_apply, Nat.cast_smul_eq_nsmul] using he

def ofCheck (e : ExactCodeEncoder.Certificate code) (h : check e = true) :
    EncodingCompleteness.Certificate code := ⟨e, check_sound e h⟩

#verify_clean values_zero
#verify_clean agrees_sound
#verify_clean values_finFlatMap
#verify_clean values_finMap
#verify_clean gram_correct
#verify_clean check_sound

end FormalRV.Compile.SparseEncodingCompleteness
