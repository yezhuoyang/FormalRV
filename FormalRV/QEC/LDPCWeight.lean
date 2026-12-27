import FormalRV.QEC.LDPCMatrix

/-!
# Row and column weights of a GF(2) matrix

This module adds the weight layer to the `BoolVec`/`BoolMat` carrier of `LDPCMatrix`. It defines
`columnWeight`, the number of `true` entries in one column, and proves that the qLDPC test is a
bound on every row and on every column (`max_row_weight_le_iff`, `max_column_weight_le_iff`,
`is_qldpc_iff`), so a degree bound is proved row by row and column by column, with no evaluation of
the matrix. It also gives the weights of the matrices a surgery builder produces: stacked matrices
(`columnWeight_append`), one entry appended to every row (`columnWeight_map_snoc`,
`columnWeight_map_snoc_false`, `weight_snoc_false`, `weight_snoc_true`) and the zero vector
(`weight_zero_vec`, `zero_vec_append_getElem?`, `zero_vec_snoc_getElem?`).
-/

namespace FormalRV.Framework.LDPC

/-- The number of `true` entries in column `j` of `mat`. -/
def columnWeight (mat : BoolMat) (j : Nat) : Nat :=
  mat.countP (fun row => row[j]? == some true)

/-- A running maximum stays within `Δ` exactly when its start and every term do. -/
private theorem foldl_max_le_iff {α : Type} (f : α → Nat) (Δ : Nat) :
    ∀ (l : List α) (a : Nat),
      l.foldl (fun acc x => Nat.max acc (f x)) a ≤ Δ ↔ a ≤ Δ ∧ ∀ x ∈ l, f x ≤ Δ
  | [], a => by simp
  | x :: l, a => by
      have hm : Nat.max a (f x) ≤ Δ ↔ a ≤ Δ ∧ f x ≤ Δ := Nat.max_le
      rw [List.foldl_cons, foldl_max_le_iff f Δ l, hm]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- A matrix has row weight at most `Δ` exactly when each of its rows has. -/
theorem max_row_weight_le_iff (mat : BoolMat) (Δ : Nat) :
    max_row_weight mat ≤ Δ ↔ ∀ row ∈ mat, (row.filter id).length ≤ Δ := by
  unfold max_row_weight
  rw [foldl_max_le_iff (fun row : BoolVec => (row.filter id).length)]
  simp only [Nat.zero_le, true_and]

/-- A fold that adds one for each element satisfying `p` counts those elements. -/
private theorem foldl_count {α : Type} (step : Nat → α → Nat) (p : α → Bool)
    (hstep : ∀ acc x, step acc x = acc + if p x then 1 else 0) :
    ∀ (l : List α) (a : Nat), l.foldl step a = a + l.countP p
  | [], a => rfl
  | x :: l, a => by
      rw [List.foldl_cons, foldl_count step p hstep l, hstep, List.countP_cons]
      omega

/-- The maximum column weight is the running maximum of the column weights. -/
theorem max_column_weight_eq (mat : BoolMat) (n : Nat) :
    max_column_weight mat n
      = (List.range n).foldl (fun acc j => Nat.max acc (columnWeight mat j)) 0 := by
  simp only [max_column_weight]
  refine congrArg (fun f => List.foldl f 0 (List.range n)) (funext fun acc => funext fun j => ?_)
  refine congrArg (Nat.max acc) ?_
  refine (foldl_count _ (fun row : BoolVec => row[j]? == some true) (fun acc row => ?_) mat 0).trans
    (Nat.zero_add _)
  cases h : row[j]? with
  | none => simp
  | some b => cases b <;> simp

/-- A matrix has column weight at most `Δ` exactly when each of its first `n` columns has. -/
theorem max_column_weight_le_iff (mat : BoolMat) (n Δ : Nat) :
    max_column_weight mat n ≤ Δ ↔ ∀ j < n, columnWeight mat j ≤ Δ := by
  rw [max_column_weight_eq, foldl_max_le_iff (columnWeight mat)]
  simp only [Nat.zero_le, true_and, List.mem_range]

/-- The qLDPC test, as a bound on every row and on every column. -/
theorem is_qldpc_iff (mat : BoolMat) (n Δ : Nat) :
    is_qldpc mat n Δ = true ↔
      (∀ row ∈ mat, (row.filter id).length ≤ Δ) ∧ ∀ j < n, columnWeight mat j ≤ Δ := by
  simp only [is_qldpc, Bool.and_eq_true, decide_eq_true_eq, max_row_weight_le_iff,
    max_column_weight_le_iff]

/-- Stacking two matrices adds their column weights. -/
theorem columnWeight_append (a b : BoolMat) (j : Nat) :
    columnWeight (a ++ b) j = columnWeight a j + columnWeight b j :=
  List.countP_append

/-- Appending one entry to every row leaves the weight of the columns that were there. -/
theorem columnWeight_map_snoc (mat : BoolMat) (n : Nat) (b : Bool)
    (hmat : ∀ row ∈ mat, row.length = n) {j : Nat} (hj : j < n) :
    columnWeight (mat.map (· ++ [b])) j = columnWeight mat j := by
  unfold columnWeight
  rw [List.countP_map]
  apply List.countP_congr
  intro row hrow
  simp only [Function.comp_apply]
  rw [List.getElem?_append_left (by rw [hmat row hrow]; exact hj)]

/-- A column of appended `false` entries has weight zero. -/
theorem columnWeight_map_snoc_false (mat : BoolMat) (n : Nat)
    (hmat : ∀ row ∈ mat, row.length = n) :
    columnWeight (mat.map (· ++ [false])) n = 0 := by
  unfold columnWeight
  rw [List.countP_eq_zero]
  intro row hrow
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
  simp [← hmat r hr]

/-- Appending `false` to a row leaves its weight. -/
theorem weight_snoc_false (row : BoolVec) :
    ((row ++ [false]).filter id).length = (row.filter id).length := by
  simp

/-- Appending `true` to a row adds one to its weight. -/
theorem weight_snoc_true (row : BoolVec) :
    ((row ++ [true]).filter id).length = (row.filter id).length + 1 := by
  simp

/-- The zero vector has weight zero. -/
theorem weight_zero_vec (n : Nat) : ((zero_vec n).filter id).length = 0 := by
  simp [zero_vec]

/-- Below its length the zero vector, whatever is appended to it, has a `false` entry. -/
theorem zero_vec_append_getElem? (n : Nat) (tail : BoolVec) {j : Nat} (hj : j < n) :
    (zero_vec n ++ tail)[j]? = some false := by
  rw [List.getElem?_append_left (by simpa [zero_vec] using hj)]
  simp [zero_vec, hj]

/-- The entry appended to the zero vector sits at its length. -/
theorem zero_vec_snoc_getElem? (n : Nat) (b : Bool) : (zero_vec n ++ [b])[n]? = some b := by
  simp [zero_vec]

end FormalRV.Framework.LDPC
