import FormalRV.Compile.CodeBlock.BlockEncodingFamily

/-!
# Whole-block reordering of a block encoder

Reordering whole virtual blocks transports the physical and logical sides of the same complete encoder. This
module defines the block `coordinates`, the permutation `relabel`, the split `split` and the isolation
`isolate`, and proves `matrix_entries`, `matrix_relabel`, `matrix_split`, `matrix_split_reindex` and
`matrix_isolate`. This supplies the coordinate change needed to isolate a freshly prepared resource from the
other blocks without imposing a geometric or surface-code layout.
-/

namespace FormalRV.Compile.BlockFamilyPermutation

open BlockEncoding
open scoped BigOperators Kronecker

def coordinates (P : Type) : (count : Nat) → Space P count ≃ (Fin count → P)
  | 0 =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i }
  | count + 1 =>
    { toFun := fun value ↦ Fin.cases value.1 (coordinates P count value.2)
      invFun := fun value ↦ (value 0, (coordinates P count).symm (fun i ↦ value i.succ))
      left_inv := fun value ↦ by simp
      right_inv := fun value ↦ by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rfl
        · simp }

variable {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

theorem matrix_entries (c : Certificate P L) (count : Nat)
    (physical : Space P count) (logical : Space L count) :
    (repeated c count).matrix physical logical =
      ∏ i : Fin count,
        c.matrix (coordinates P count physical i) (coordinates L count logical i) := by
  induction count with
  | zero =>
    simp [repeated, identity]
    rfl
  | succ count ih =>
    simp only [repeated, pair, Matrix.kroneckerMap_apply, Fin.prod_univ_succ,
      coordinates, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]
    rw [ih]

def relabel (σ : Equiv.Perm (Fin count)) : Equiv.Perm (Space P count) :=
  (coordinates P count).trans
    ((Equiv.arrowCongr σ (Equiv.refl P)).trans (coordinates P count).symm)

omit [Fintype P] [DecidableEq P] in
theorem relabel_coordinates (σ : Equiv.Perm (Fin count)) (value : Space P count)
    (i : Fin count) :
    coordinates P count (relabel σ value) i = coordinates P count value (σ.symm i) := by
  simp [relabel, Equiv.arrowCongr, Function.comp_def]

theorem matrix_relabel (c : Certificate P L) (σ : Equiv.Perm (Fin count)) :
    (repeated c count).matrix.submatrix (relabel σ) (relabel σ) =
      (repeated c count).matrix := by
  ext physical logical
  simp only [Matrix.submatrix_apply, matrix_entries, relabel_coordinates]
  exact Fintype.prod_equiv σ.symm _ _ (fun _ ↦ rfl)

def split (P : Type) (left right : Nat) :
    Space P (left + right) ≃ Space P left × Space P right :=
  (coordinates P (left + right)).trans
    ((Equiv.arrowCongr (finSumFinEquiv : Fin left ⊕ Fin right ≃ Fin (left + right)).symm
      (Equiv.refl P)).trans
        ((Equiv.sumArrowEquivProdArrow (Fin left) (Fin right) P).trans
          (Equiv.prodCongr (coordinates P left).symm (coordinates P right).symm)))

omit [Fintype P] [DecidableEq P] in
theorem split_left (value : Space P (left + right)) (i : Fin left) :
    coordinates P left ((split P left right value).1) i =
      coordinates P (left + right) value (i.castAdd right) := by
  simp [split, Equiv.arrowCongr, Function.comp_def]

omit [Fintype P] [DecidableEq P] in
theorem split_right (value : Space P (left + right)) (i : Fin right) :
    coordinates P right ((split P left right value).2) i =
      coordinates P (left + right) value (i.natAdd left) := by
  simp [split, Equiv.arrowCongr, Function.comp_def]

theorem matrix_split (c : Certificate P L) (physical : Space P (left + right))
    (logical : Space L (left + right)) :
    (repeated c (left + right)).matrix physical logical =
      ((repeated c left).matrix ⊗ₖ (repeated c right).matrix)
        (split P left right physical) (split L left right logical) := by
  simp only [Matrix.kroneckerMap_apply, matrix_entries, split_left, split_right]
  exact Fin.prod_univ_add _

theorem matrix_split_reindex (c : Certificate P L) (left right : Nat) :
    (repeated c (left + right)).matrix.submatrix (split P left right).symm
        (split L left right).symm =
      (repeated c left).matrix ⊗ₖ (repeated c right).matrix := by
  ext physical logical
  simp only [Matrix.submatrix_apply, matrix_split, Equiv.apply_symm_apply]

def isolate (P : Type) (left right : Nat) (σ : Equiv.Perm (Fin (left + right))) :
    Space P left × Space P right ≃ Space P (left + right) :=
  (split P left right).symm.trans (relabel σ)

omit [Fintype P] [DecidableEq P] in
theorem isolate_selected (σ : Equiv.Perm (Fin (left + right)))
    (a : Space P left) (b : Space P right) (i : Fin left) :
    coordinates P (left + right) (isolate P left right σ (a, b)) (σ (i.castAdd right)) =
      coordinates P left a i := by
  simp only [isolate, Equiv.trans_apply, relabel_coordinates, Equiv.symm_apply_apply]
  have he := split_left ((split P left right).symm (a, b)) i
  simpa only [Equiv.apply_symm_apply] using! he.symm

theorem matrix_isolate (c : Certificate P L) (left right : Nat)
    (σ : Equiv.Perm (Fin (left + right))) :
    (repeated c (left + right)).matrix.submatrix (isolate P left right σ)
        (isolate L left right σ) =
      (repeated c left).matrix ⊗ₖ (repeated c right).matrix := by
  change ((repeated c (left + right)).matrix.submatrix (relabel σ) (relabel σ)).submatrix
    (split P left right).symm (split L left right).symm = _
  rw [matrix_relabel, matrix_split_reindex]

#verify_clean coordinates
#verify_clean matrix_entries
#verify_clean relabel_coordinates
#verify_clean matrix_relabel
#verify_clean split_left
#verify_clean split_right
#verify_clean matrix_split
#verify_clean matrix_split_reindex
#verify_clean isolate_selected
#verify_clean matrix_isolate

end FormalRV.Compile.BlockFamilyPermutation
