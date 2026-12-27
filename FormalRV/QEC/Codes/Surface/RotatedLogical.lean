import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.QEC.LogicalFinder
import FormalRV.QEC.GF2Rank
import FormalRV.QEC.GF2Witness
import Mathlib.Data.List.Nodup

/-!
# Logical X̄ and Z̄ operators of the rotated surface code

On the `d × d` data grid of `rotatedSurface d`, this module defines the logical X̄ as X on column 0
(`logicalXSupp`, `logicalX`) and the logical Z̄ as Z on row 0 (`logicalZSupp`, `logicalZ`), and the
validity predicates `isXLogical` and `isZLogical`: commuting with every opposite-type check and
lying outside the row space of the same-type checks. Both are proved valid at every distance
`d ≥ 1` (`logicalX_valid`, `logicalZ_valid`): each operator commutes with the opposite checks
because every such face meets column 0, or row 0, in an even number of qubits, and it lies outside
the row space of its own checks because the other operator separates it
(`inRowspace_eq_false_of_separated`). `logicalXZ_anticommute` shows the two operators anticommute,
so they form a logical pair. The statements at `d = 3, 5, 7, 27` are instances.
-/

namespace FormalRV.QEC.Codes.Surface

open FormalRV.Framework.LDPC
open FormalRV.QEC FormalRV.QEC.LogicalFinder

/-! ## §1. The logical-operator supports. -/

/-- Column `col` of the `d×d` grid: `{ridx d r col : r < d}`. -/
def colSupp (d col : Nat) : List Nat := (List.range d).map (fun r => ridx d r col)

/-- Row `row` of the `d×d` grid: `{ridx d row c : c < d}`. -/
def rowSupp' (d row : Nat) : List Nat := (List.range d).map (fun c => ridx d row c)

/-- **The logical X̄ support**: column 0. -/
def logicalXSupp (d : Nat) : List Nat := colSupp d 0

/-- **The logical Z̄ support**: row 0. -/
def logicalZSupp (d : Nat) : List Nat := rowSupp' d 0

/-- X̄ as a length-`d²` Boolean row. -/
def logicalX (d : Nat) : BoolVec := suppRow d (logicalXSupp d)

/-- Z̄ as a length-`d²` Boolean row. -/
def logicalZ (d : Nat) : BoolVec := suppRow d (logicalZSupp d)

/-! ## §2. Validity predicates. -/

/-- A support is a valid X-LOGICAL of code `d`: it commutes with every
Z-check (`gf2dot = 0`) and is NOT in the row-space of the X-checks. -/
def isXLogical (d : Nat) (v : BoolVec) : Bool :=
  ((rotatedSurface d).hz.all (fun r => ! gf2dot r v))
    && ! inRowspace (rotatedSurface d).hx v

/-- A support is a valid Z-LOGICAL of code `d`: commutes with every X-check
and is NOT in the row-space of the Z-checks. -/
def isZLogical (d : Nat) (v : BoolVec) : Bool :=
  ((rotatedSurface d).hx.all (fun r => ! gf2dot r v))
    && ! inRowspace (rotatedSurface d).hz v

/-! ## §3. Validity at every distance.

Column 0 and row 0 are duplicate-free supports inside the grid, so their inner products with the
check rows are overlap parities (`dotBit_suppRow_of_nodup`). A Z-type face meets column 0 in zero
or two qubits, an X-type face meets row 0 in zero or two qubits, and column 0 meets row 0 in the
corner qubit alone. -/

/-- A cell of the grid lies on column `col` exactly when it is in that column. -/
theorem ridx_mem_colSupp {d r c col : Nat} (hc : c < d) (hcol : col < d) :
    ridx d r c ∈ colSupp d col ↔ r < d ∧ c = col := by
  unfold colSupp
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r', hr', h⟩
    rw [ridx_inj hcol hc] at h
    omega
  · rintro ⟨hr, rfl⟩; exact ⟨r, hr, rfl⟩

/-- A cell of the grid lies on row `row` exactly when it is in that row. -/
theorem ridx_mem_rowSupp' {d r c row : Nat} (hc : c < d) :
    ridx d r c ∈ rowSupp' d row ↔ r = row := by
  unfold rowSupp'
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c', hc', h⟩
    rw [ridx_inj hc' hc] at h
    omega
  · rintro rfl; exact ⟨c, hc, rfl⟩

/-- A column of the grid has no repeated qubit. -/
theorem colSupp_nodup (d col : Nat) (hcol : col < d) : (colSupp d col).Nodup := by
  unfold colSupp
  refine List.Nodup.map_on ?_ List.nodup_range
  intro r _ r' _ h
  exact ((ridx_inj hcol hcol).mp h).1

/-- A column of the grid lies inside the grid. -/
theorem colSupp_lt (d col : Nat) (hcol : col < d) : ∀ q ∈ colSupp d col, q < d * d := by
  intro q hq
  unfold colSupp at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact ridx_lt (List.mem_range.mp hr) hcol

/-- A Z-type face meets column 0 in an even number of qubits. -/
theorem faceSupp_colSupp_even {d a b : Nat} (ha1 : 1 ≤ a) (had : a < d) (hb : b ≤ d) :
    (faceSupp d a b).countP (fun q => decide (q ∈ colSupp d 0)) % 2 = 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Nat → Bool, P = fun q => decide (q ∈ colSupp d 0) := ⟨_, rfl⟩
  have hm : ∀ r c, c < d → P (ridx d r c) = decide (r < d ∧ c = 0) := by
    intro r c hc
    rw [hP]
    exact decide_eq_decide.mpr (ridx_mem_colSupp hc (by omega))
  rw [← hP]
  unfold faceSupp
  by_cases h3 : 1 ≤ b <;> by_cases h4 : b < d <;>
    simp (disch := omega) only [ha1, had, h3, h4, and_self, and_false, true_and, ite_true,
      ite_false, List.nil_append, List.append_nil, List.cons_append, List.countP_cons,
      List.countP_nil, hm, decide_eq_true_eq] <;>
    split_ifs <;> omega

/-- An X-type face meets row 0 in an even number of qubits. -/
theorem faceSupp_rowSupp_even {d a b : Nat} (hb1 : 1 ≤ b) (hbd : b < d) :
    (faceSupp d a b).countP (fun q => decide (q ∈ rowSupp' d 0)) % 2 = 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Nat → Bool, P = fun q => decide (q ∈ rowSupp' d 0) := ⟨_, rfl⟩
  have hm : ∀ r c, c < d → P (ridx d r c) = decide (r = 0) := by
    intro r c hc
    rw [hP]
    exact decide_eq_decide.mpr (ridx_mem_rowSupp' hc)
  rw [← hP]
  unfold faceSupp
  by_cases h1 : 1 ≤ a <;> by_cases h2 : a < d <;>
    simp (disch := omega) only [h1, h2, hb1, hbd, and_self, and_true, ite_true, ite_false,
      List.nil_append, List.append_nil, List.cons_append, List.countP_cons, List.countP_nil, hm,
      decide_eq_true_eq] <;>
    split_ifs <;> omega

/-- Column 0 and row 0 meet in one qubit, the corner. -/
theorem colSupp_rowSupp_count {d : Nat} (hd : 1 ≤ d) :
    (colSupp d 0).countP (fun q => decide (q ∈ rowSupp' d 0)) = 1 := by
  unfold colSupp
  rw [List.countP_map]
  have h : ((fun q => decide (q ∈ rowSupp' d 0)) ∘ fun r => ridx d r 0)
      = fun r => decide (r ∈ [0]) && true := by
    funext r
    simp only [Function.comp, Bool.and_true, List.mem_singleton]
    exact decide_eq_decide.mpr (ridx_mem_rowSupp' (by omega))
  rw [h, countP_range_mem d (fun _ => true) [0] (List.nodup_singleton 0)
    (by intro q hq; simp only [List.mem_singleton] at hq; omega)]
  rfl

/-- Every Z-check of the rotated code commutes with X̄. -/
theorem hz_orthogonal_logicalX (d : Nat) :
    ∀ r ∈ (rotatedSurface d).hz, dotBit r (logicalX d) = false := by
  intro r hr
  simp only [rotatedSurface, colourChecks, List.mem_map] at hr
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := hr
  rw [mem_colourFaces] at hp
  obtain ⟨⟨ha, hb⟩, hact, hcol⟩ := hp
  have hZ : (a + b) % 2 = 1 := by
    have h := hcol
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    omega
  have hTB := faceActive_odd hact hZ
  show dotBit (suppRow d (faceSupp d a b)) (suppRow d (colSupp d 0)) = false
  rw [dotBit_suppRow_of_nodup d _ _ (faceSupp_nodup d a b hb) (faceSupp_lt d a b ha hb),
    faceSupp_colSupp_even (by omega) (by omega) hb]
  rfl

/-- Every X-check of the rotated code commutes with Z̄. -/
theorem hx_orthogonal_logicalZ (d : Nat) :
    ∀ r ∈ (rotatedSurface d).hx, dotBit r (logicalZ d) = false := by
  intro r hr
  simp only [rotatedSurface, colourChecks, List.mem_map] at hr
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := hr
  rw [mem_colourFaces] at hp
  obtain ⟨⟨ha, hb⟩, hact, hcol⟩ := hp
  have hX : (a + b) % 2 = 0 := by simpa using hcol
  have hLR := faceActive_even hact hX
  show dotBit (suppRow d (faceSupp d a b)) (suppRow d (rowSupp' d 0)) = false
  rw [dotBit_suppRow_of_nodup d _ _ (faceSupp_nodup d a b hb) (faceSupp_lt d a b ha hb),
    faceSupp_rowSupp_even (by omega) (by omega)]
  rfl

/-- **X̄ and Z̄ anticommute at every distance**: they meet in the corner qubit alone. -/
theorem logicalXZ_anticommute (d : Nat) (hd : 1 ≤ d) : dotBit (logicalX d) (logicalZ d) = true := by
  show dotBit (suppRow d (colSupp d 0)) (suppRow d (rowSupp' d 0)) = true
  rw [dotBit_suppRow_of_nodup d _ _ (colSupp_nodup d 0 (by omega)) (colSupp_lt d 0 (by omega)),
    colSupp_rowSupp_count hd]
  rfl

/-- **X̄ is a valid logical operator of the rotated surface code at every distance.** -/
theorem logicalX_valid (d : Nat) (hd : 1 ≤ d) : isXLogical d (logicalX d) = true := by
  unfold isXLogical
  rw [Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    intro r hr
    rw [gf2dot_eq_dotBit, hz_orthogonal_logicalX d r hr]
    rfl
  · have h : inRowspace (rotatedSurface d).hx (logicalX d) = false :=
      inRowspace_eq_false_of_separated (d * d) (colourChecks_rows_len d true)
        (suppRow_length d _) (suppRow_length d _) (hx_orthogonal_logicalZ d)
        (logicalXZ_anticommute d hd)
    rw [h]
    rfl

/-- **Z̄ is a valid logical operator of the rotated surface code at every distance.** -/
theorem logicalZ_valid (d : Nat) (hd : 1 ≤ d) : isZLogical d (logicalZ d) = true := by
  unfold isZLogical
  rw [Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    intro r hr
    rw [gf2dot_eq_dotBit, hx_orthogonal_logicalZ d r hr]
    rfl
  · have h : inRowspace (rotatedSurface d).hz (logicalZ d) = false :=
      inRowspace_eq_false_of_separated (d * d) (colourChecks_rows_len d false)
        (suppRow_length d _) (suppRow_length d _) (hz_orthogonal_logicalX d)
        (by rw [dotBit_comm]; exact logicalXZ_anticommute d hd)
    rw [h]
    rfl

/-! ## §4. Validity at the GE2021 distance and small distances. -/

/-- X̄ is a valid logical operator at `d = 3`. -/
theorem logicalX3_valid : isXLogical 3 (logicalX 3) = true := logicalX_valid 3 (by decide)
/-- Z̄ is a valid logical operator at `d = 3`. -/
theorem logicalZ3_valid : isZLogical 3 (logicalZ 3) = true := logicalZ_valid 3 (by decide)
/-- X̄ is a valid logical operator at `d = 5`. -/
theorem logicalX5_valid : isXLogical 5 (logicalX 5) = true := logicalX_valid 5 (by decide)
/-- Z̄ is a valid logical operator at `d = 5`. -/
theorem logicalZ5_valid : isZLogical 5 (logicalZ 5) = true := logicalZ_valid 5 (by decide)
/-- X̄ is a valid logical operator at `d = 7`. -/
theorem logicalX7_valid : isXLogical 7 (logicalX 7) = true := logicalX_valid 7 (by decide)
/-- Z̄ is a valid logical operator at `d = 7`. -/
theorem logicalZ7_valid : isZLogical 7 (logicalZ 7) = true := logicalZ_valid 7 (by decide)

/-- **X̄ of the GE2021 distance-27 patch is a valid logical operator.** -/
theorem logicalX27_valid : isXLogical 27 (logicalX 27) = true := logicalX_valid 27 (by decide)

/-- **Z̄ of the GE2021 distance-27 patch is a valid logical operator.** -/
theorem logicalZ27_valid : isZLogical 27 (logicalZ 27) = true := logicalZ_valid 27 (by decide)

/-- X̄ and Z̄ of the distance-27 patch anticommute: they meet in one qubit, the corner, so they
are a logical pair. -/
theorem logicalXZ27_anticommute : gf2dot (logicalX 27) (logicalZ 27) = true :=
  (gf2dot_eq_dotBit _ _).trans (logicalXZ_anticommute 27 (by decide))

/-- The X̄ support has the code distance `d` (a length-`d` string). -/
theorem logicalXSupp27_length : (logicalXSupp 27).length = 27 := by decide

end FormalRV.QEC.Codes.Surface
