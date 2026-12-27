import FormalRV.QEC.Codes.Surface.RotatedLogical
import FormalRV.QEC.LDPCWeight

/-!
# Check weights of the rotated surface code

This module bounds the row and column weights of `rotatedSurface d` at every distance. A check acts
on the at most four data qubits of its face (`faceSupp_length_le`, `colourChecks_row_weight`), and a
data qubit lies on at most two faces of each colour (`colourFaces_count_le`,
`colourChecks_column_weight`), so the code is qLDPC with bound 4 (`rotatedSurface_is_qldpc`). The
logical operators `logicalX d` and `logicalZ d` have weight `d` (`logicalX_weight`,
`logicalZ_weight`). The proofs count on the supports (`suppRow_weight`, `suppRow_getElem?`,
`columnWeight_colourChecks`) and build no check matrix.
-/

namespace FormalRV.QEC.Codes.Surface

open FormalRV.QEC
open FormalRV.Framework.LDPC

/-! ## Row weights. -/

/-- The row of a duplicate-free support inside the grid has the size of the support as weight. -/
theorem suppRow_weight (d : Nat) (s : List Nat) (hs : s.Nodup) (hlt : ∀ q ∈ s, q < d * d) :
    ((suppRow d s).filter id).length = s.length := by
  unfold suppRow
  rw [← List.countP_eq_length_filter, List.countP_map]
  have hfun : (id ∘ fun q => decide (q ∈ s)) = fun q => decide (q ∈ s) && (fun _ => true) q := by
    funext q
    simp
  rw [hfun, countP_range_mem (d * d) (fun _ => true) s hs hlt]
  simp

/-- Entry `j` of a support row says whether qubit `j` is in the support. -/
theorem suppRow_getElem? (d : Nat) (s : List Nat) {j : Nat} (hj : j < d * d) :
    (suppRow d s)[j]? = some (decide (j ∈ s)) := by
  unfold suppRow
  rw [List.getElem?_map, List.getElem?_range hj]
  rfl

/-- A face of the dual lattice has at most four data qubits. -/
theorem faceSupp_length_le (d a b : Nat) : (faceSupp d a b).length ≤ 4 := by
  unfold faceSupp
  simp only [List.length_append]
  split_ifs <;> simp

/-- Every check of the rotated surface code has weight at most four. -/
theorem colourChecks_row_weight (d : Nat) (xColour : Bool) :
    ∀ row ∈ colourChecks d xColour, (row.filter id).length ≤ 4 := by
  intro row hrow
  unfold colourChecks at hrow
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := List.mem_map.mp hrow
  rw [mem_colourFaces] at hp
  obtain ⟨⟨ha, hb⟩, -, -⟩ := hp
  rw [suppRow_weight d _ (faceSupp_nodup d a b hb) (faceSupp_lt d a b ha hb)]
  exact faceSupp_length_le d a b

/-! ## Column weights. -/

/-- The faces of one colour are listed once each. -/
theorem colourFaces_nodup (d : Nat) (xColour : Bool) : (colourFaces d xColour).Nodup := by
  unfold colourFaces
  exact (List.nodup_range.product List.nodup_range).filter _

/-- The weight of a column of the check matrix of one colour is the number of faces of that colour
on the qubit. -/
theorem columnWeight_colourChecks (d : Nat) (xColour : Bool) {j : Nat} (hj : j < d * d) :
    columnWeight (colourChecks d xColour) j
      = (colourFaces d xColour).countP (fun p => decide (j ∈ faceSupp d p.1 p.2)) := by
  unfold columnWeight colourChecks
  rw [List.countP_map]
  apply List.countP_congr
  intro p _
  simp only [Function.comp_apply, suppRow_getElem? d _ hj]
  simp

/-- A data qubit lies on at most two faces of one colour: of the four faces around it, two have
each colour. -/
theorem colourFaces_count_le (d : Nat) (xColour : Bool) {r c : Nat} (hc : c < d) :
    (colourFaces d xColour).countP (fun p => decide (ridx d r c ∈ faceSupp d p.1 p.2)) ≤ 2 := by
  rw [List.countP_eq_length_filter]
  have hmem : ∀ p ∈ (colourFaces d xColour).filter
      (fun p => decide (ridx d r c ∈ faceSupp d p.1 p.2)),
      (p.1 = r ∨ p.1 = r + 1) ∧ (p.2 = c ∨ p.2 = c + 1) ∧ ((p.1 + p.2) % 2 == 0) = xColour := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hcol, hin⟩ := List.mem_filter.mp hp
    rw [mem_colourFaces] at hcol
    obtain ⟨⟨-, hb⟩, -, hcolour⟩ := hcol
    have h := (ridx_mem_faceSupp hc hb).mp (of_decide_eq_true hin)
    exact ⟨by omega, by omega, hcolour⟩
  have hnodup : (((colourFaces d xColour).filter
      (fun p => decide (ridx d r c ∈ faceSupp d p.1 p.2))).map Prod.fst).Nodup := by
    refine List.Nodup.map_on ?_ ((colourFaces_nodup d xColour).filter _)
    intro p hp q hq hpq
    obtain ⟨-, h2, h3⟩ := hmem p hp
    obtain ⟨-, h2', h3'⟩ := hmem q hq
    have hpar := h3.trans h3'.symm
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at hpar
    exact Prod.ext hpq (by omega)
  have hsub : ((colourFaces d xColour).filter
      (fun p => decide (ridx d r c ∈ faceSupp d p.1 p.2))).map Prod.fst ⊆ [r, r + 1] := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    simpa using (hmem p hp).1
  simpa using hnodup.length_le_of_subset hsub

/-- Every column of the check matrix of one colour has weight at most two. -/
theorem colourChecks_column_weight (d : Nat) (xColour : Bool) {j : Nat} (hj : j < d * d) :
    columnWeight (colourChecks d xColour) j ≤ 2 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  rw [columnWeight_colourChecks d xColour hj]
  obtain ⟨r, c, hc, rfl⟩ : ∃ r c, c < d ∧ j = ridx d r c :=
    ⟨j / d, j % d, Nat.mod_lt _ hd, (Nat.div_add_mod' j d).symm⟩
  exact colourFaces_count_le d xColour hc

/-- **The rotated surface code is qLDPC with bound 4 at every distance**: every check acts on at
most four qubits and every qubit is in at most two checks of each type. -/
theorem rotatedSurface_is_qldpc (d : Nat) : (rotatedSurface d).is_qldpc_code 4 = true := by
  unfold CSSCode.is_qldpc_code
  rw [Bool.and_eq_true, is_qldpc_iff, is_qldpc_iff]
  exact ⟨⟨colourChecks_row_weight d true,
      fun j hj => Nat.le_trans (colourChecks_column_weight d true hj) (by decide)⟩,
    colourChecks_row_weight d false,
    fun j hj => Nat.le_trans (colourChecks_column_weight d false hj) (by decide)⟩

/-! ## The logical operators. -/

/-- A row of the grid has no repeated qubit. -/
theorem rowSupp'_nodup (d row : Nat) : (rowSupp' d row).Nodup := by
  unfold rowSupp'
  refine List.Nodup.map_on ?_ List.nodup_range
  intro c hc c' hc' h
  exact ((ridx_inj (List.mem_range.mp hc) (List.mem_range.mp hc')).mp h).2

/-- A row of the grid lies inside the grid. -/
theorem rowSupp'_lt (d row : Nat) (hrow : row < d) : ∀ q ∈ rowSupp' d row, q < d * d := by
  intro q hq
  unfold rowSupp' at hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  exact ridx_lt hrow (List.mem_range.mp hc)

/-- X̄ has weight `d`: it acts on one column of the grid. -/
theorem logicalX_weight (d : Nat) (hd : 1 ≤ d) : ((logicalX d).filter id).length = d := by
  unfold logicalX logicalXSupp
  rw [suppRow_weight d _ (colSupp_nodup d 0 (by omega)) (colSupp_lt d 0 (by omega))]
  simp [colSupp]

/-- Z̄ has weight `d`: it acts on one row of the grid. -/
theorem logicalZ_weight (d : Nat) (hd : 1 ≤ d) : ((logicalZ d).filter id).length = d := by
  unfold logicalZ logicalZSupp
  rw [suppRow_weight d _ (rowSupp'_nodup d 0) (rowSupp'_lt d 0 (by omega))]
  simp [rowSupp']

end FormalRV.QEC.Codes.Surface
