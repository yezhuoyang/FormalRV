/-
  FormalRV.QEC.Codes.Surface.RotatedSurfaceCount
  ──────────────────────────────────────────────
  **THE STABILIZER COUNT OF THE ROTATED PATCH, AT EVERY DISTANCE.**

  `RotatedSurface.lean` pins `|hx| + |hz|` by `decide` at `d = 3` and `d = 27`.  That is enough to
  justify ONE number (728, the value the VM ships as `checks_per_block`) and nothing else — a
  distance SWEEP built on it is extrapolating a decided instance.  This file proves the closed form

      |hx d| + |hz d|  =  d² − 1                                   for every `d`

  so `checks_per_round` becomes a quantity DERIVED FROM THE CODE rather than a declared constant
  that happens to have been checked at one distance.

  ## Why this is parity-free

  The obvious argument splits on `d % 2` — every edge row of the face lattice keeps the faces of one
  parity, and which parity that is flips with `d`.  That argument needs `Odd d` and duplicates every
  case.  It is not the argument used here.

  Counting rows of the `(d+1) × (d+1)` face lattice `a ∈ [0, d]`:

    * `a = 0`      keeps `b ∈ [1, d−1]` with `b` even              — the corners `b ∈ {0, d}` die
    * `a = d`      keeps `b ∈ [1, d−1]` with `b + d` even          — likewise
    * `1 ≤ a < d`  keeps ALL `d−1` interior `b`, plus `b = 0` iff `a` odd, plus `b = d` iff `a + d`
                   odd

  Summing the middle rows contributes `(d−1)² + #{a odd} + #{a + d odd}`.  Now pair the leftovers
  ACROSS the decomposition rather than evaluating them:

      #{b ∈ [1,d−1] : b even}      + #{a ∈ [1,d−1] : a odd}       = d − 1
      #{b ∈ [1,d−1] : b + d even}  + #{a ∈ [1,d−1] : a + d odd}   = d − 1

  Each pair is a predicate and its negation over the SAME list, so each sums to that list's length by
  `countP_parity_split` — no case on `d % 2` ever appears.  Total
  `= (d−1)² + 2(d−1) = (d−1)(d+1) = d² − 1`.

  ## Scope

  This is the COUNT, which is what the syndrome-bandwidth argument consumes.  It is not a proof that
  `rotatedSurface d` is a valid CSS code at every `d` — that is `rotatedSurface{3,5,7,27}_valid`,
  still instance-wise, and is a separate (geometric even-overlap) obligation.  A reader pricing a
  decoder needs the count; a reader trusting the code needs both.

  No `sorry`, no `axiom`, no `native_decide`, no `decide` on a bound parameter.
-/
import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Codes.Surface

/-! ## §1. Three generic list-counting lemmas.

None of these mentions the surface code; they are the reusable half of the argument. -/

/-- **A predicate and its negation partition a list.**  Stated at the shifted parity
`(x + k) % 2` so that ONE lemma serves both leftover pairs (`k = 0` on the `a = 0` row,
`k = d` on the `a = d` row). -/
theorem countP_parity_split (k : Nat) (l : List Nat) :
    l.countP (fun x => (x + k) % 2 == 0) + l.countP (fun x => (x + k) % 2 == 1)
      = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      have h : (x + k) % 2 = 0 ∨ (x + k) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases h with h | h <;> simp [h] <;> omega

/-- **Splitting a filter by a Boolean tag** — the two colours of `colourFaces` are the `Q = true`
and `Q = false` halves of one filter, so their lengths sum to the untagged count. -/
theorem countP_bool_split {α : Type _} (A Q : α → Bool) (l : List α) :
    l.countP (fun x => A x && Q x) + l.countP (fun x => A x && !Q x)
      = l.countP A := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons]
      cases hA : A x <;> cases hQ : Q x <;> simp [hA, hQ] <;> omega

/-- **Summing a per-element `constant + two indicators` formula.**  The hypothesis is only required
`∀ a ∈ L`, which is what lets the caller use the interior bounds `1 ≤ a < d`. -/
theorem sum_map_split (L : List Nat) (c : Nat) (g h : Nat → Bool) (f : Nat → Nat)
    (hf : ∀ a ∈ L, f a = c + (if g a then 1 else 0) + (if h a then 1 else 0)) :
    (L.map f).sum = L.length * c + L.countP g + L.countP h := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons,
          List.countP_cons, List.countP_cons]
      rw [hf x (List.mem_cons_self ..), ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))]
      have hs : (xs.length + 1) * c = xs.length * c + c := Nat.succ_mul _ _
      cases g x <;> cases h x <;> simp <;> omega

/-! ## §2. The face lattice, decomposed. -/

/-- The `(d+1) × (d+1)` face lattice, exactly as `colourFaces` builds it. -/
def gridPairs (d : Nat) : List (Nat × Nat) :=
  (List.range (d + 1)).flatMap (fun a => (List.range (d + 1)).map (fun b => (a, b)))

theorem colourFaces_eq (d : Nat) (x : Bool) :
    colourFaces d x
      = (gridPairs d).filter (fun p => faceActive d p.1 p.2 && (((p.1 + p.2) % 2 == 0) == x)) :=
  rfl

/-- `[0 … d] = 0 :: [1 … d−1] ++ [d]` — the row decomposition the whole count runs on. -/
theorem range_split (m : Nat) :
    List.range (m + 2) = 0 :: (List.range' 1 m ++ [m + 1]) := by
  rw [List.range_eq_range', List.range'_succ]
  congr 1
  have : List.range' 1 (m + 1) = List.range' 1 m ++ [1 + 1 * m] := List.range'_concat
  simpa [Nat.add_comm] using this

/-! ## §3. `faceActive` at each region of the lattice.

Four positions matter: the four corners (dead), the two horizontal edge rows, the two vertical edge
columns, and the bulk (always live). -/

section Face
variable (m a b : Nat)

/-- Bulk faces — interior in both coordinates — always carry a stabilizer. -/
theorem faceActive_bulk (ha : 1 ≤ a) (ha' : a ≤ m) (hb : 1 ≤ b) (hb' : b ≤ m) :
    faceActive (m + 1) a b = true := by
  have h1 : (a == 0) = false := by simp; omega
  have h2 : (a == m + 1) = false := by simp; omega
  have h3 : (b == 0) = false := by simp; omega
  have h4 : (b == m + 1) = false := by simp; omega
  have h5 : a < m + 1 := by omega
  have h6 : b < m + 1 := by omega
  simp [faceActive, faceSupp, h1, h2, h3, h4, h5, h6]

/-- The four corner faces are dead (`onTB && onLR`). -/
theorem faceActive_corner_00 : faceActive (m + 1) 0 0 = false := by
  simp [faceActive, faceSupp]

theorem faceActive_corner_0d : faceActive (m + 1) 0 (m + 1) = false := by
  simp [faceActive, faceSupp]

theorem faceActive_corner_d0 : faceActive (m + 1) (m + 1) 0 = false := by
  simp [faceActive, faceSupp]

theorem faceActive_corner_dd : faceActive (m + 1) (m + 1) (m + 1) = false := by
  simp [faceActive, faceSupp]

/-- Top edge row `a = 0`: keeps `b` with `b` even. -/
theorem faceActive_top (hb : 1 ≤ b) (hb' : b ≤ m) :
    faceActive (m + 1) 0 b = ((b + 0) % 2 == 0) := by
  have h3 : (b == 0) = false := by simp; omega
  have h4 : (b == m + 1) = false := by simp; omega
  have h6 : b < m + 1 := by omega
  simp [faceActive, faceSupp, h3, h4, h6]

/-- Bottom edge row `a = d`: keeps `b` with `b + d` even. -/
theorem faceActive_bottom (hb : 1 ≤ b) (hb' : b ≤ m) :
    faceActive (m + 1) (m + 1) b = ((b + (m + 1)) % 2 == 0) := by
  have h3 : (b == 0) = false := by simp; omega
  have h4 : (b == m + 1) = false := by simp; omega
  have h6 : b < m + 1 := by omega
  simp [faceActive, faceSupp, h3, h4, h6, Nat.add_comm]

/-- Left edge column `b = 0`: keeps `a` with `a` odd. -/
theorem faceActive_left (ha : 1 ≤ a) (ha' : a ≤ m) :
    faceActive (m + 1) a 0 = ((a + 0) % 2 == 1) := by
  have h1 : (a == 0) = false := by simp; omega
  have h2 : (a == m + 1) = false := by simp; omega
  have h5 : a < m + 1 := by omega
  simp [faceActive, faceSupp, h1, h2, h5]

/-- Right edge column `b = d`: keeps `a` with `a + d` odd. -/
theorem faceActive_right (ha : 1 ≤ a) (ha' : a ≤ m) :
    faceActive (m + 1) a (m + 1) = ((a + (m + 1)) % 2 == 1) := by
  have h1 : (a == 0) = false := by simp; omega
  have h2 : (a == m + 1) = false := by simp; omega
  have h5 : a < m + 1 := by omega
  simp [faceActive, faceSupp, h1, h2, h5]

end Face

/-! ## §4. Row counts. -/

/-- Active faces in row `a` of the lattice. -/
def rowCount (d a : Nat) : Nat := (List.range (d + 1)).countP (fun b => faceActive d a b)

theorem mem_mid {m x : Nat} (hx : x ∈ List.range' 1 m) : 1 ≤ x ∧ x ≤ m := by
  rw [List.mem_range'_1] at hx; omega

theorem rowCount_top (m : Nat) :
    rowCount (m + 1) 0 = (List.range' 1 m).countP (fun b => (b + 0) % 2 == 0) := by
  unfold rowCount
  rw [range_split, List.countP_cons, List.countP_append, List.countP_cons]
  rw [faceActive_corner_00, faceActive_corner_0d]
  have : (List.range' 1 m).countP (fun b => faceActive (m + 1) 0 b)
       = (List.range' 1 m).countP (fun b => (b + 0) % 2 == 0) := by
    apply List.countP_congr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_mid hx
    rw [faceActive_top _ _ h1 h2]
  simp [this]

theorem rowCount_bottom (m : Nat) :
    rowCount (m + 1) (m + 1) = (List.range' 1 m).countP (fun b => (b + (m + 1)) % 2 == 0) := by
  unfold rowCount
  rw [range_split, List.countP_cons, List.countP_append, List.countP_cons]
  rw [faceActive_corner_d0, faceActive_corner_dd]
  have : (List.range' 1 m).countP (fun b => faceActive (m + 1) (m + 1) b)
       = (List.range' 1 m).countP (fun b => (b + (m + 1)) % 2 == 0) := by
    apply List.countP_congr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_mid hx
    rw [faceActive_bottom _ _ h1 h2]
  simp [this]

theorem rowCount_mid (m a : Nat) (ha : 1 ≤ a) (ha' : a ≤ m) :
    rowCount (m + 1) a
      = m + (if ((a + 0) % 2 == 1) then 1 else 0)
          + (if ((a + (m + 1)) % 2 == 1) then 1 else 0) := by
  unfold rowCount
  rw [range_split, List.countP_cons, List.countP_append, List.countP_cons]
  rw [faceActive_left _ _ ha ha', faceActive_right _ _ ha ha']
  have hbulk : (List.range' 1 m).countP (fun b => faceActive (m + 1) a b)
             = (List.range' 1 m).length := by
    rw [List.countP_eq_length]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_mid hx
    exact faceActive_bulk _ _ _ ha ha' h1 h2
  rw [hbulk, List.length_range']
  simp
  omega

/-! ## §5. The count. -/

theorem gridPairs_countP (d : Nat) :
    (gridPairs d).countP (fun p => faceActive d p.1 p.2)
      = ((List.range (d + 1)).map (rowCount d)).sum := by
  unfold gridPairs rowCount
  rw [List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [Function.comp_def, List.countP_map]

/-- Both colours together count every active face. -/
theorem faces_total (d : Nat) :
    (colourFaces d true).length + (colourFaces d false).length
      = ((List.range (d + 1)).map (rowCount d)).sum := by
  rw [colourFaces_eq, colourFaces_eq, ← List.countP_eq_length_filter,
      ← List.countP_eq_length_filter, ← gridPairs_countP]
  have e1 : (fun p : Nat × Nat => faceActive d p.1 p.2 && (((p.1 + p.2) % 2 == 0) == true))
          = (fun p : Nat × Nat => faceActive d p.1 p.2 && ((p.1 + p.2) % 2 == 0)) := by
    funext p; simp
  have e2 : (fun p : Nat × Nat => faceActive d p.1 p.2 && (((p.1 + p.2) % 2 == 0) == false))
          = (fun p : Nat × Nat => faceActive d p.1 p.2 && !((p.1 + p.2) % 2 == 0)) := by
    funext p; cases hq : ((p.1 + p.2) % 2 == 0) <;> simp [hq]
  rw [e1, e2]
  exact countP_bool_split _ _ _

/-- **The rotated patch carries exactly `d² − 1` stabilizers, at every distance.** -/
theorem rotatedSyndromeQubits_eq (d : Nat) : rotatedSyndromeQubits d = d * d - 1 := by
  match d with
  | 0 => rfl
  | (m + 1) =>
      unfold rotatedSyndromeQubits
      rw [hx_length_eq_faces, hz_length_eq_faces, faces_total, range_split,
          List.map_cons, List.sum_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons]
      rw [rowCount_top, rowCount_bottom]
      rw [sum_map_split (List.range' 1 m) m (fun a => (a + 0) % 2 == 1)
            (fun a => (a + (m + 1)) % 2 == 1) (rowCount (m + 1))
            (fun a ha => by obtain ⟨h1, h2⟩ := mem_mid ha; exact rowCount_mid m a h1 h2)]
      have p1 := countP_parity_split 0 (List.range' 1 m)
      have p2 := countP_parity_split (m + 1) (List.range' 1 m)
      rw [List.length_range'] at p1 p2 ⊢
      -- `omega` treats `m * m` and `(m+1) * (m+1)` as UNRELATED atoms; link them by hand.
      have hexp : (m + 1) * (m + 1) = m * m + m + (m + 1) := by
        rw [Nat.mul_succ, Nat.succ_mul]
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at p1 ⊢
      omega

/-- The `d = 27` instance the VM ships, now a COROLLARY of the parametric count rather than a
separate `decide`. -/
theorem rotatedSyndromeQubits_27 : rotatedSyndromeQubits 27 = 728 := by
  rw [rotatedSyndromeQubits_eq]

#verify_clean FormalRV.QEC.Codes.Surface.countP_parity_split
#verify_clean FormalRV.QEC.Codes.Surface.countP_bool_split
#verify_clean FormalRV.QEC.Codes.Surface.sum_map_split
#verify_clean FormalRV.QEC.Codes.Surface.range_split
#verify_clean FormalRV.QEC.Codes.Surface.faceActive_bulk
#verify_clean FormalRV.QEC.Codes.Surface.faceActive_top
#verify_clean FormalRV.QEC.Codes.Surface.faceActive_bottom
#verify_clean FormalRV.QEC.Codes.Surface.faceActive_left
#verify_clean FormalRV.QEC.Codes.Surface.faceActive_right
#verify_clean FormalRV.QEC.Codes.Surface.rowCount_top
#verify_clean FormalRV.QEC.Codes.Surface.rowCount_bottom
#verify_clean FormalRV.QEC.Codes.Surface.rowCount_mid
#verify_clean FormalRV.QEC.Codes.Surface.gridPairs_countP
#verify_clean FormalRV.QEC.Codes.Surface.faces_total
#verify_clean FormalRV.QEC.Codes.Surface.rotatedSyndromeQubits_eq
#verify_clean FormalRV.QEC.Codes.Surface.rotatedSyndromeQubits_27

end FormalRV.QEC.Codes.Surface
