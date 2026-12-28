import FormalRV.QEC.CSSCode
import Mathlib.Tactic.SplitIfs

/-!
# The rotated surface code [[d², 1, d]] and its qubit counts

This module defines `rotatedSurface d`, the rotated planar surface code with `d²` data qubits on a
grid indexed by `ridx d r c = r·d + c` and one stabilizer per active dual-lattice face (`faceSupp`,
`faceActive`, `colourFaces`): X-type when `a + b` is even and Z-type when odd, with corner faces
dropped and each boundary keeping one type. It proves `rotatedSurface_well_shaped` for every `d`,
the CSS condition and validity for every `d` (`rotatedSurface_css`, `rotatedSurface_valid`), and
the check counts by kernel `decide` after rewriting with `hx_length_eq_faces` and
`hz_length_eq_faces`. It defines
`rotatedSyndromeQubits` and `rotatedPhysicalQubits`, with 1457 physical qubits per round at
`d = 27` (`rotated27_physical`), 111 fewer than the per-patch footprint `2(d+1)²`
(`rotated27_vs_paper_footprint`).
-/

namespace FormalRV.QEC.Codes.Surface

open FormalRV.QEC
open FormalRV.Framework.LDPC

/-! ## §1. The face → support construction. -/

/-- Linear index of data qubit `(r, c)` in the `d × d` grid. -/
def ridx (d r c : Nat) : Nat := r * d + c

/-- The in-grid data qubits supported by dual face `(a, b)` (its four
corner data qubits `{(a−1,b−1),(a−1,b),(a,b−1),(a,b)}` clipped to the
grid).  `Nat` underflow is guarded by the `1 ≤ a` / `1 ≤ b` tests. -/
def faceSupp (d a b : Nat) : List Nat :=
  (if 1 ≤ a ∧ 1 ≤ b then [ridx d (a - 1) (b - 1)] else [])
    ++ (if 1 ≤ a ∧ b < d then [ridx d (a - 1) b] else [])
    ++ (if a < d ∧ 1 ≤ b then [ridx d a (b - 1)] else [])
    ++ (if a < d ∧ b < d then [ridx d a b] else [])

/-- A face carries a stabilizer: nonempty support, not a corner face, and
the boundary trim (top/bottom face-edges keep only X-type `(a+b)` even;
left/right keep only Z-type `(a+b)` odd). -/
def faceActive (d a b : Nat) : Bool :=
  let onTB := a == 0 || a == d
  let onLR := b == 0 || b == d
  !(faceSupp d a b).isEmpty
    && !(onTB && onLR)
    && (!onTB || (a + b) % 2 == 0)
    && (!onLR || (a + b) % 2 == 1)

/-- Active faces of a given checkerboard colour (`xColour = true` ⇒ X-type,
`a+b` even). -/
def colourFaces (d : Nat) (xColour : Bool) : List (Nat × Nat) :=
  ((List.range (d + 1)).flatMap (fun a =>
    (List.range (d + 1)).map (fun b => (a, b)))).filter
      (fun p => faceActive d p.1 p.2
        && ((p.1 + p.2) % 2 == 0) == xColour)

/-- A support as a length-`d²` Boolean row. -/
def suppRow (d : Nat) (supp : List Nat) : BoolVec :=
  (List.range (d * d)).map (fun q => decide (q ∈ supp))

/-- The check matrix of one colour. -/
def colourChecks (d : Nat) (xColour : Bool) : BoolMat :=
  (colourFaces d xColour).map (fun p => suppRow d (faceSupp d p.1 p.2))

/-- **The rotated surface code `[[d², 1, d]]`.** -/
def rotatedSurface (d : Nat) : CSSCode :=
  { n := d * d
    hx := colourChecks d true
    hz := colourChecks d false }

/-! ## §2. Structural facts. -/

/-- `d²` data qubits — the footprint-exact count (vs the unrotated
`d² + (d−1)²`). -/
@[simp] theorem rotatedSurface_n (d : Nat) : (rotatedSurface d).n = d * d := rfl

/-- Every check row has length `d²` (well-shaped by construction). -/
theorem suppRow_length (d : Nat) (supp : List Nat) :
    (suppRow d supp).length = d * d := by
  unfold suppRow
  rw [List.length_map, List.length_range]

theorem colourChecks_rows_len (d : Nat) (xColour : Bool) :
    ∀ row ∈ colourChecks d xColour, row.length = d * d := by
  intro row hrow
  unfold colourChecks at hrow
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hrow
  exact suppRow_length d _

/-- **The rotated patch is well-shaped at every distance** (parametric). -/
theorem rotatedSurface_well_shaped (d : Nat) :
    (rotatedSurface d).well_shaped = true := by
  unfold CSSCode.well_shaped FormalRV.Framework.LDPC.matrix_has_n_cols
  rw [Bool.and_eq_true]
  constructor <;> rw [List.all_eq_true] <;> intro row hrow <;>
    rw [decide_eq_true_eq]
  · exact colourChecks_rows_len d true row hrow
  · exact colourChecks_rows_len d false row hrow

/-! ## §3. Validity at every distance.

Two support rows are orthogonal exactly when the supports share an even number of qubits
(`dotBit_suppRow_of_nodup`), and an X-type face and a Z-type face of the rotated lattice always do
(`faceSupp_overlap_even`). This gives the CSS condition for every `d` with no computation on the
check matrices. -/

/-! ### Support rows: the inner product is the parity of the overlap. -/

/-- Counting over `range n` the members of a duplicate-free list `s` below `n` that satisfy `P` is
counting over `s`. -/
theorem countP_range_mem (n : Nat) (P : Nat → Bool) (s : List Nat) (hs : s.Nodup)
    (hlt : ∀ q ∈ s, q < n) :
    (List.range n).countP (fun q => decide (q ∈ s) && P q) = s.countP P := by
  have hperm : ((List.range n).filter (fun q => decide (q ∈ s))).Perm s := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hs).mpr
    intro a
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hlt a h, h⟩⟩
  have hfun : (fun q => decide (q ∈ s) && P q) = (fun a => P a && decide (a ∈ s)) := by
    funext q; exact Bool.and_comm _ _
  rw [hfun, ← List.countP_filter, hperm.countP_eq]

/-- The inner product of two support rows is the parity of the number of common qubits. -/
theorem dotBit_suppRow (d : Nat) (s t : List Nat) :
    dotBit (suppRow d s) (suppRow d t)
      = decide ((List.range (d * d)).countP (fun q => decide (q ∈ s) && decide (q ∈ t)) % 2 =
      1) := by
  unfold dotBit suppRow
  rw [List.zip_map', List.countP_map]
  rfl

/-- For a duplicate-free support inside the grid the overlap is counted on the support itself. -/
theorem dotBit_suppRow_of_nodup (d : Nat) (s t : List Nat) (hs : s.Nodup)
    (hlt : ∀ q ∈ s, q < d * d) :
    dotBit (suppRow d s) (suppRow d t)
      = decide (s.countP (fun q => decide (q ∈ t)) % 2 = 1) := by
  rw [dotBit_suppRow, countP_range_mem _ _ s hs hlt]

/-! ### The grid index. -/

/-- The grid index is injective on columns inside the grid. -/
theorem ridx_inj {d r c r' c' : Nat} (hc : c < d) (hc' : c' < d) :
    ridx d r c = ridx d r' c' ↔ r = r' ∧ c = c' := by
  unfold ridx
  constructor
  · intro h
    rcases Nat.lt_trichotomy r r' with hlt | heq | hgt
    · have h1 : (r + 1) * d ≤ r' * d := Nat.mul_le_mul_right d hlt
      have h2 : (r + 1) * d = r * d + d := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · subst heq; exact ⟨rfl, by omega⟩
    · have h1 : (r' + 1) * d ≤ r * d := Nat.mul_le_mul_right d hgt
      have h2 : (r' + 1) * d = r' * d + d := by rw [Nat.add_mul, Nat.one_mul]
      omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- A cell of the grid has an index below `d²`. -/
theorem ridx_lt {d r c : Nat} (hr : r < d) (hc : c < d) : ridx d r c < d * d := by
  unfold ridx
  have h1 : (r + 1) * d ≤ d * d := Nat.mul_le_mul_right d hr
  have h2 : (r + 1) * d = r * d + d := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### The support of a face. -/

/-- Membership in the support of a face, corner by corner. -/
theorem mem_faceSupp (d a b q : Nat) :
    q ∈ faceSupp d a b ↔
      ((1 ≤ a ∧ 1 ≤ b) ∧ q = ridx d (a - 1) (b - 1)) ∨ ((1 ≤ a ∧ b < d) ∧ q = ridx d (a - 1) b)
        ∨ ((a < d ∧ 1 ≤ b) ∧ q = ridx d a (b - 1)) ∨ ((a < d ∧ b < d) ∧ q = ridx d a b) := by
  simp only [faceSupp, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, or_assoc]

/-- The support of a face of the dual lattice lies inside the grid. -/
theorem faceSupp_lt (d a b : Nat) (ha : a ≤ d) (hb : b ≤ d) : ∀ q ∈ faceSupp d a b, q < d * d := by
  intro q hq
  rw [mem_faceSupp] at hq
  rcases hq with ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ <;>
    exact ridx_lt (by omega) (by omega)

/-- A cell `(r, c)` of the grid lies on face `(a, b)` exactly when the face is at the cell or one
step down and right of it. -/
theorem ridx_mem_faceSupp {d a b r c : Nat} (hc : c < d) (hb : b ≤ d) :
    ridx d r c ∈ faceSupp d a b ↔ (r + 1 = a ∨ (r = a ∧ a < d)) ∧ (c + 1 = b ∨ c = b) := by
  rw [mem_faceSupp]
  constructor
  · rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
    · rw [ridx_inj (r' := a - 1) (c' := b - 1) hc (by omega)] at h; omega
    · rw [ridx_inj (r' := a - 1) (c' := b) hc h2] at h; omega
    · rw [ridx_inj (r' := a) (c' := b - 1) hc (by omega)] at h; omega
    · rw [ridx_inj (r' := a) (c' := b) hc h2] at h; omega
  · rintro ⟨hr, hcb⟩
    rcases hr with hr | ⟨hr, had⟩ <;> rcases hcb with hcb | hcb
    · exact Or.inl ⟨⟨by omega, by omega⟩,
        (ridx_inj (r' := a - 1) (c' := b - 1) hc (by omega)).mpr ⟨by omega, by omega⟩⟩
    · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩,
        (ridx_inj (r' := a - 1) (c' := b) hc (by omega)).mpr ⟨by omega, by omega⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩,
        (ridx_inj (r' := a) (c' := b - 1) hc (by omega)).mpr ⟨by omega, by omega⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩,
        (ridx_inj (r' := a) (c' := b) hc (by omega)).mpr ⟨by omega, by omega⟩⟩))

/-- The support of a face has no repeated qubit. -/
theorem faceSupp_nodup (d a b : Nat) (hb : b ≤ d) : (faceSupp d a b).Nodup := by
  unfold faceSupp
  by_cases h1 : 1 ≤ a <;> by_cases h2 : a < d <;> by_cases h3 : 1 ≤ b <;> by_cases h4 : b < d <;>
    simp (disch := omega) [h1, h2, h3, h4, ridx_inj] <;> omega

/-! ### The faces of one colour. -/

/-- A face is listed under a colour exactly when it lies on the dual lattice, is active and has that
colour. -/
theorem mem_colourFaces {d : Nat} {xColour : Bool} {a b : Nat} :
    (a, b) ∈ colourFaces d xColour
      ↔ (a ≤ d ∧ b ≤ d) ∧ faceActive d a b = true ∧ ((a + b) % 2 == 0) = xColour := by
  unfold colourFaces
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', ha', b', hb', rfl, rfl⟩, h1, h2⟩
    exact ⟨⟨by omega, by omega⟩, h1, h2⟩
  · rintro ⟨⟨ha, hb⟩, h1, h2⟩
    exact ⟨⟨a, by omega, b, by omega, rfl, rfl⟩, h1, h2⟩

/-- An active X-type face is not on the left or right edge. -/
theorem faceActive_even {d a b : Nat} (h : faceActive d a b = true) (hpar : (a + b) % 2 = 0) :
    b ≠ 0 ∧ b ≠ d := by
  simp only [faceActive, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  omega

/-- An active Z-type face is not on the top or bottom edge. -/
theorem faceActive_odd {d a b : Nat} (h : faceActive d a b = true) (hpar : (a + b) % 2 = 1) :
    a ≠ 0 ∧ a ≠ d := by
  simp only [faceActive, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  omega

/-! ### An X-type face and a Z-type face share an even number of qubits. -/

/-- An X-type face away from the left and right edges and a Z-type face away from the top and
bottom edges share an even number of qubits: none, or the two ends of a common edge. -/
theorem faceSupp_overlap_even {d a b a' b' : Nat} (ha : a ≤ d) (hb1 : 1 ≤ b) (hbd : b < d)
    (ha1' : 1 ≤ a') (had' : a' < d) (hb' : b' ≤ d)
    (hX : (a + b) % 2 = 0) (hZ : (a' + b') % 2 = 1) :
    (faceSupp d a b).countP (fun q => decide (q ∈ faceSupp d a' b')) % 2 = 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Nat → Bool, P = fun q => decide (q ∈ faceSupp d a' b') := ⟨_, rfl⟩
  have hm : ∀ r c, c < d → P (ridx d r c)
      = decide ((r + 1 = a' ∨ (r = a' ∧ a' < d)) ∧ (c + 1 = b' ∨ c = b')) := by
    intro r c hc
    rw [hP]
    exact decide_eq_decide.mpr (ridx_mem_faceSupp hc hb')
  rw [← hP]
  unfold faceSupp
  by_cases h1 : 1 ≤ a <;> by_cases h2 : a < d <;>
    simp (disch := omega) only [h1, h2, hb1, hbd, and_self, and_true,
      ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append, List.countP_cons,
      List.countP_nil, hm, decide_eq_true_eq] <;>
    split_ifs <;> omega

/-- **The rotated surface code satisfies the CSS condition at every distance.** -/
theorem rotatedSurface_css (d : Nat) : (rotatedSurface d).css_condition = true := by
  unfold CSSCode.css_condition
  rw [orthogonal_iff]
  intro ra hra rb hrb
  simp only [rotatedSurface, colourChecks, List.mem_map] at hra hrb
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := hra
  obtain ⟨⟨a', b'⟩, hq, rfl⟩ := hrb
  rw [mem_colourFaces] at hp hq
  obtain ⟨⟨ha, hb⟩, hact, hcol⟩ := hp
  obtain ⟨⟨ha', hb'⟩, hact', hcol'⟩ := hq
  have hX : (a + b) % 2 = 0 := by simpa using hcol
  have hZ : (a' + b') % 2 = 1 := by
    have h := hcol'
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    omega
  have hLR := faceActive_even hact hX
  have hTB := faceActive_odd hact' hZ
  show dotBit (suppRow d (faceSupp d a b)) (suppRow d (faceSupp d a' b')) = false
  rw [dotBit_suppRow_of_nodup d _ _ (faceSupp_nodup d a b hb) (faceSupp_lt d a b ha hb),
    faceSupp_overlap_even ha (by omega) (by omega) (by omega) (by omega) hb' hX hZ]
  rfl

/-- **The rotated surface code is a valid CSS code at every distance.** -/
theorem rotatedSurface_valid (d : Nat) : (rotatedSurface d).valid = true := by
  unfold CSSCode.valid
  rw [rotatedSurface_well_shaped, rotatedSurface_css]
  rfl

/-! ## §4. Validity at the audit distances. -/

/-- `d = 3`: the [[9,1,3]] rotated code is a valid CSS code. -/
theorem rotatedSurface3_valid : (rotatedSurface 3).valid = true := rotatedSurface_valid 3

/-- `d = 3`: 8 stabilizers (`d² − 1`), 4 X + 4 Z. -/
theorem rotatedSurface3_counts :
    (rotatedSurface 3).hx.length = 4 ∧ (rotatedSurface 3).hz.length = 4 := by
  decide

/-- `d = 5`: the [[25,1,5]] rotated code is valid CSS. -/
theorem rotatedSurface5_valid : (rotatedSurface 5).valid = true := rotatedSurface_valid 5

/-- `d = 7`: the [[49,1,7]] rotated code is valid CSS. -/
theorem rotatedSurface7_valid : (rotatedSurface 7).valid = true := rotatedSurface_valid 7

/-! ## §5. Syndrome-qubit accounting (footprint-exact).

`hx` is `(colourFaces d _).map suppRow`, and each `suppRow` is a `d²`-element Boolean list. Asking
the kernel for `hx.length` on the matrix forces it to build every row: at `d = 27` that is
364 × 729 ≈ 265 000 booleans per axis.

`List.length_map` says the length of a map is the length of the underlying list, so the rows are
never needed: counting `colourFaces 27 _` is a filter over `28² = 784` pairs, which the kernel does
comfortably. The counts below rewrite with `hx_length_eq_faces` and `hz_length_eq_faces` and then
decide. -/

/-- The X-check count is the count of active X-coloured faces — no rows built. -/
theorem hx_length_eq_faces (d : Nat) :
    (rotatedSurface d).hx.length = (colourFaces d true).length := by
  simp [rotatedSurface, colourChecks]

/-- The Z-check count is the count of active Z-coloured faces. -/
theorem hz_length_eq_faces (d : Nat) :
    (rotatedSurface d).hz.length = (colourFaces d false).length := by
  simp [rotatedSurface, colourChecks]

/-- Total syndrome qubits of the rotated patch: `|hx| + |hz|`. -/
def rotatedSyndromeQubits (d : Nat) : Nat :=
  (rotatedSurface d).hx.length + (rotatedSurface d).hz.length

/-- Total physical qubits of one syndrome-extraction round of the rotated
patch: `d²` data `+` syndrome ancillas. -/
def rotatedPhysicalQubits (d : Nat) : Nat :=
  (rotatedSurface d).n + rotatedSyndromeQubits d

/-- `d = 3`: 9 data + 8 syndrome = 17 physical. -/
theorem rotated3_physical : rotatedPhysicalQubits 3 = 17 := by decide

/-- `d = 5`: 25 data + 24 syndrome = 49 physical, by kernel `decide` after `hx_length_eq_faces`. -/
theorem rotated5_physical : rotatedPhysicalQubits 5 = 49 := by
  simp only [rotatedPhysicalQubits, rotatedSyndromeQubits, rotatedSurface_n,
             hx_length_eq_faces, hz_length_eq_faces]
  decide

/-! ## §6. The GE2021 audit instance: the rotated `[[729, 1, 27]]` patch. -/

/-- **The GE2021 data patch**: the rotated surface code the paper uses is a valid CSS code at
distance 27, an instance of `rotatedSurface_valid`. -/
theorem rotatedSurface27_valid : (rotatedSurface 27).valid = true := rotatedSurface_valid 27

set_option maxRecDepth 40000 in
/-- `d = 27`: 729 data qubits, 364 X-checks + 364 Z-checks = 728 syndrome
(`= d² − 1`), by kernel `decide` after `hx_length_eq_faces`. -/
theorem rotatedSurface27_counts :
    (rotatedSurface 27).n = 729
      ∧ (rotatedSurface 27).hx.length = 364
      ∧ (rotatedSurface 27).hz.length = 364 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [hx_length_eq_faces]; decide
  · rw [hz_length_eq_faces]; decide

/-- **The footprint-exact GE2021 patch**: 729 data + 728 syndrome = 1457
physical qubits per extraction round — the paper's rotated `[[729,1,27]]`
patch before inter-patch spacing (`2(d+1)² = 1568` adds the 111-qubit
routing border). -/
theorem rotated27_physical : rotatedPhysicalQubits 27 = 1457 := by
  unfold rotatedPhysicalQubits rotatedSyndromeQubits
  rw [(rotatedSurface27_counts).2.1, (rotatedSurface27_counts).2.2]
  rfl

/-- The paper's per-patch footprint `2(d+1)²` decomposes exactly as the
rotated patch (data + syndrome) plus the routing border. -/
theorem rotated27_vs_paper_footprint :
    rotatedPhysicalQubits 27 = 1457        -- data + syndrome (this code)
      ∧ 2 * (27 + 1) * (27 + 1) = 1568     -- paper per-patch (with spacing)
      ∧ 1568 - 1457 = 111 := by            -- the routing border
  exact ⟨rotated27_physical, by decide, by decide⟩

end FormalRV.QEC.Codes.Surface
