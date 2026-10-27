import FormalRV.QEC.GF2Linearity
import FormalRV.Verifier.ProofGate

/-!
# Witnessed GF(2) row-space membership and non-membership

This module replaces trust in `rank` and `inRowspace` with checkable certificates.
`memWitness mat v sel` accepts when the selected combination of rows equals `v`, and
`memWitness_sound` turns that into `InRowspace`; `sepWitness mat v w` accepts a functional `w`
orthogonal to every row of `mat` but not to `v`, and `sepWitness_sound` proves this refutes
membership, through
`dotBit_row_combination_of_orthogonal`. `witness_exclusion` shows the two witnesses cannot both
hold, and the Steane matrix `steaneH` exercises both (`steane_mem_sound`, `steane_sep_sound`).
Neither primitive calls `rank`, `rowReduce` or `inRowspace`.

## Why witnesses

`GF2Rank.lean` defines `leadIdx`, `reduceVec`, `rowReduce`, `rank` and `inRowspace` with no
parametric correctness theorem, yet the clauses of `SympGadget.verify` rest on `rank` and
`inRowspace`. Proving `rank = dim span` for a Gaussian elimination over `List Bool` would verify a
search where only a check is needed. Following the certificate-producing compiler with a small
trusted checker, both directions are witnessed instead: the soundness of `memWitness` is
definitional (the selection is the proof), and non-membership, the hard direction for a rank
computation, becomes a one-line orthogonality check.
-/

namespace FormalRV.Framework.LDPC

/-! ## §1. RECTANGULARITY, AND THE LENGTH OF A COMBINATION.

`vec_xor` and `dotBit` both truncate to the shorter argument, so the bilinearity lemma
`dotBit_vec_xor` carries length hypotheses.  To discharge them we need to know how long a
`row_combination` is.  It is `n` — except for the genuinely degenerate case where the selection
picks nothing, which returns `[]` rather than `zero_vec n`.  That wart in `row_combination` is why
the lemma below is a disjunction, and the `[]` branch is harmless because `dotBit [] w = false`. -/

/-- Every row of `mat` has length `n`. -/
def RectAt (n : Nat) (mat : BoolMat) : Prop := ∀ r ∈ mat, r.length = n

/-- The decidable form, for certificates. -/
def rectAtB (n : Nat) (mat : BoolMat) : Bool := mat.all (fun r => r.length == n)

theorem rectAtB_sound {n : Nat} {mat : BoolMat} (h : rectAtB n mat = true) : RectAt n mat := by
  intro r hr
  have := (List.all_eq_true.mp h) r hr
  simpa using this

theorem vec_xor_length : ∀ (a b : BoolVec), (vec_xor a b).length = min a.length b.length
  | [], b => by simp [vec_xor]
  | _ :: _, [] => by simp [vec_xor]
  | a :: as, b :: bs => by
      show (vec_xor (a :: as) (b :: bs)).length = _
      simp only [vec_xor, List.length_cons, vec_xor_length as bs]
      omega

/-- **A combination of rows is either empty or full width.**  `∀` selection, `∀` rectangular
matrix — no hypothesis on the selection's length. -/
theorem row_combination_length (n : Nat) :
    ∀ (sel : BoolVec) (mat : BoolMat), RectAt n mat →
      row_combination sel mat = [] ∨ (row_combination sel mat).length = n := by
  intro sel
  induction sel with
  | nil => intro mat _; exact Or.inl rfl
  | cons b ts ih =>
      intro mat hrect
      cases mat with
      | nil => exact Or.inl rfl
      | cons r tm =>
          have hrect' : RectAt n tm := fun x hx => hrect x (List.mem_cons_of_mem _ hx)
          have hr : r.length = n := hrect r (List.mem_cons_self)
          cases b with
          | false =>
              show row_combination ts tm = [] ∨ (row_combination ts tm).length = n
              exact ih tm hrect'
          | true =>
              show (match row_combination ts tm with
                    | [] => r
                    | acc => vec_xor r acc) = [] ∨
                   (match row_combination ts tm with
                    | [] => r
                    | acc => vec_xor r acc).length = n
              cases h : row_combination ts tm with
              | nil => exact Or.inr hr
              | cons a as =>
                  refine Or.inr ?_
                  have hlen : (a :: as).length = n := by
                    rcases ih tm hrect' with h0 | h1
                    · exact absurd (h ▸ h0) (by simp)
                    · exact h ▸ h1
                  show (vec_xor r (a :: as)).length = n
                  rw [vec_xor_length, hr, hlen, Nat.min_self]

/-! ## §2. MEMBERSHIP, WITNESSED. -/

/-- `v` lies in the GF(2) rowspace of `mat`: there is a selection of rows whose sum is `v`.
This is the MATHEMATICAL statement; `GF2Rank.inRowspace` is a decision procedure for it that
carries no proof, and nothing below uses that procedure. -/
def InRowspace (mat : BoolMat) (v : BoolVec) : Prop :=
  ∃ sel : BoolVec, row_combination sel mat = v

/-- The checkable form: the caller supplies the combination. -/
def memWitness (mat : BoolMat) (v sel : BoolVec) : Bool :=
  row_combination sel mat == v

/-- **A MEMBERSHIP WITNESS IS A PROOF.**  No search, no `rowReduce`, no trusted algorithm —
the certificate carries the combination and the checker recomputes it. -/
theorem memWitness_sound {mat : BoolMat} {v sel : BoolVec}
    (h : memWitness mat v sel = true) : InRowspace mat v :=
  ⟨sel, by simpa [memWitness] using h⟩

theorem memWitness_complete {mat : BoolMat} {v sel : BoolVec}
    (h : row_combination sel mat = v) : memWitness mat v sel = true := by
  simp [memWitness, h]

/-! ## §3. NON-MEMBERSHIP, WITNESSED BY A SEPARATING FUNCTIONAL.

This is the direction a rank computation makes expensive and a witness makes free.  `v` is NOT in
the rowspace of `mat` exactly when some functional kills every row of `mat` but not `v`; over
`GF(2)` the functional is just a vector, paired by `dotBit`. -/

/-- **THE WORKHORSE.**  If `w` annihilates every row of `mat`, it annihilates every combination of
rows.  ∀ selection.  This is the linearity fact the whole section rests on, and it is where
`dotBit_vec_xor` is finally used for something. -/
theorem dotBit_row_combination_of_orthogonal (n : Nat) (w : BoolVec) (hw : w.length = n) :
    ∀ (sel : BoolVec) (mat : BoolMat), RectAt n mat →
      (∀ r ∈ mat, dotBit r w = false) →
      dotBit (row_combination sel mat) w = false := by
  intro sel
  induction sel with
  | nil => intro mat _ _; exact dotBit_nil_left w
  | cons b ts ih =>
      intro mat hrect horth
      cases mat with
      | nil => exact dotBit_nil_left w
      | cons r tm =>
          have hrect' : RectAt n tm := fun x hx => hrect x (List.mem_cons_of_mem _ hx)
          have horth' : ∀ x ∈ tm, dotBit x w = false := fun x hx =>
            horth x (List.mem_cons_of_mem _ hx)
          have hr : r.length = n := hrect r (List.mem_cons_self)
          have hrw : dotBit r w = false := horth r (List.mem_cons_self)
          cases b with
          | false =>
              show dotBit (row_combination ts tm) w = false
              exact ih tm hrect' horth'
          | true =>
              show dotBit (match row_combination ts tm with
                           | [] => r
                           | acc => vec_xor r acc) w = false
              cases h : row_combination ts tm with
              | nil => exact hrw
              | cons a as =>
                  have hlen : (a :: as).length = n := by
                    rcases row_combination_length n ts tm hrect' with h0 | h1
                    · exact absurd (h ▸ h0) (by simp)
                    · exact h ▸ h1
                  have hacc : dotBit (a :: as) w = false := by
                    have := ih tm hrect' horth'
                    rwa [h] at this
                  show dotBit (vec_xor r (a :: as)) w = false
                  rw [dotBit_vec_xor r (a :: as) w (by rw [hr, hlen]) (by rw [hr, hw]),
                      hrw, hacc]
                  rfl

/-- The checkable form: `w` kills every row of `mat` and does not kill `v`. -/
def sepWitness (mat : BoolMat) (v w : BoolVec) : Bool :=
  mat.all (fun r => ! dotBit r w) && dotBit v w

/-- **A SEPARATING WITNESS REFUTES MEMBERSHIP.**  For EVERY selection — so this is genuine
non-membership, not "the search failed". -/
theorem sepWitness_sound (n : Nat) {mat : BoolMat} {v w : BoolVec}
    (hrect : RectAt n mat) (hw : w.length = n)
    (h : sepWitness mat v w = true) : ¬ InRowspace mat v := by
  rintro ⟨sel, hsel⟩
  have horth : ∀ r ∈ mat, dotBit r w = false := by
    intro r hr
    have := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).1) r hr
    simpa using this
  have hzero : dotBit v w = false := by
    rw [← hsel]
    exact dotBit_row_combination_of_orthogonal n w hw sel mat hrect horth
  have hone : dotBit v w = true := ((Bool.and_eq_true _ _).mp h).2
  rw [hzero] at hone
  exact Bool.false_ne_true hone

/-! ## §4. THE TWO WITNESSES ARE EXCLUSIVE.

A certificate format that admits both would be worthless: an implementer could satisfy whichever
clause was convenient.  They cannot both hold. -/

theorem witness_exclusion (n : Nat) {mat : BoolMat} {v w sel : BoolVec}
    (hrect : RectAt n mat) (hw : w.length = n)
    (hmem : memWitness mat v sel = true) : sepWitness mat v w = false := by
  cases hs : sepWitness mat v w with
  | false => rfl
  | true => exact absurd (memWitness_sound hmem) (sepWitness_sound n hrect hw hs)

/-! ## §5. NON-VACUITY.

Every lemma above is `∀`-quantified, so it could in principle be about an empty class.  These
closed instances show both witnesses fire on a real matrix. -/

/-- The Steane parity-check matrix, as a rectangular GF(2) matrix. -/
theorem steaneH_rect : RectAt 7 steaneH := rectAtB_sound (by decide)

/-- `0111100` IS in Steane's rowspace: rows 1 and 2 sum to it (`{3,4,5,6}+{1,2,5,6}={1,2,3,4}`). -/
theorem steane_mem :
    memWitness steaneH [false,true,true,true,true,false,false] [true,true,false] = true := by decide

/-- ...so the witness discharges membership. -/
theorem steane_mem_sound :
    InRowspace steaneH [false,true,true,true,true,false,false] :=
  memWitness_sound steane_mem

/-- **AND `1000000` IS NOT** — refuted by a FUNCTIONAL, not by a failed search.  The all-ones
vector is a Hamming codeword, so it is orthogonal to every Steane check (all of weight 4); it pairs
non-trivially with `1000000`.  Every Steane row has even weight, so no rank computation is
involved anywhere in this refutation. -/
theorem steane_sep :
    sepWitness steaneH [true,false,false,false,false,false,false]
      [true,true,true,true,true,true,true] = true := by decide

theorem steane_sep_sound :
    ¬ InRowspace steaneH [true,false,false,false,false,false,false] :=
  sepWitness_sound 7 steaneH_rect (by decide) steane_sep

/-- **AND THE EXCLUSION IS REAL** on this instance: the same functional cannot separate a vector
that a witness has already placed inside the rowspace. -/
theorem steane_exclusion :
    sepWitness steaneH [false,true,true,true,true,false,false]
      [true,true,true,true,true,true,true] = false :=
  witness_exclusion 7 steaneH_rect (by decide) steane_mem

/-! ## §6. THE GATE. -/

#verify_clean rectAtB_sound
#verify_clean vec_xor_length
#verify_clean row_combination_length
#verify_clean memWitness_sound
#verify_clean memWitness_complete
#verify_clean dotBit_row_combination_of_orthogonal
#verify_clean sepWitness_sound
#verify_clean witness_exclusion
#verify_clean steaneH_rect
#verify_clean steane_mem
#verify_clean steane_mem_sound
#verify_clean steane_sep
#verify_clean steane_sep_sound
#verify_clean steane_exclusion

end FormalRV.Framework.LDPC
