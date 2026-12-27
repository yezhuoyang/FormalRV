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
computation, becomes a one-line orthogonality check. The one fact about the computed test that the
code corpus needs is proved in §6: a separating functional forces `inRowspace mat v = false`
(`inRowspace_eq_false_of_separated`), so non-membership is available for a whole code family
without running the elimination.
-/

namespace FormalRV.Framework.LDPC

/-! ## §1. Rectangularity, and the length of a combination.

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

/-! ## §2. Membership, witnessed. -/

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

/-! ## §3. Non-membership, witnessed by a separating functional.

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

/-! ## §4. The two witnesses are exclusive.

A certificate format that admits both would be worthless: an implementer could satisfy whichever
clause was convenient.  They cannot both hold. -/

theorem witness_exclusion (n : Nat) {mat : BoolMat} {v w sel : BoolVec}
    (hrect : RectAt n mat) (hw : w.length = n)
    (hmem : memWitness mat v sel = true) : sepWitness mat v w = false := by
  cases hs : sepWitness mat v w with
  | false => rfl
  | true => exact absurd (memWitness_sound hmem) (sepWitness_sound n hrect hw hs)

/-! ## §5. Non-vacuity.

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

/-! ## §6. A separating witness and the computed test.

`inRowspace` of `GF2Rank` answers by Gaussian elimination. A functional that annihilates every row
also annihilates every pivot and is unchanged by every reduction step, so a separating witness
forces the computed answer to be no (`inRowspace_eq_false_of_separated`). -/

/-- A vector with no set bit is orthogonal to every vector. -/
theorem dotBit_eq_false_of_all_false :
    ∀ (a b : BoolVec), a.all (fun x => !x) = true → dotBit a b = false
  | [], b, _ => dotBit_nil_left b
  | _ :: _, [], _ => dotBit_nil_right _
  | x :: xs, y :: ys, h => by
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨rfl, hxs⟩ := h
      have ih := dotBit_eq_false_of_all_false xs ys hxs
      simpa [dotBit, List.countP_cons] using ih

/-- One step of `reduceVec`: reduce against the first pivot, then against the rest. -/
theorem reduceVec_cons (p : BoolVec) (ps : BoolMat) (v : BoolVec) :
    reduceVec (p :: ps) v = reduceVec ps (match leadIdx p with
      | none => v
      | some j => if v.getD j false then vec_xor v p else v) := rfl

/-- Reducing `v` against pivots that a functional `w` annihilates keeps the width of `v` and its
inner product with `w`. -/
theorem reduceVec_dotBit (n : Nat) (w : BoolVec) (hw : w.length = n) :
    ∀ (pivots : BoolMat) (v : BoolVec), RectAt n pivots → v.length = n →
      (∀ p ∈ pivots, dotBit p w = false) →
      (reduceVec pivots v).length = n ∧ dotBit (reduceVec pivots v) w = dotBit v w := by
  intro pivots
  induction pivots with
  | nil => intro v _ hv _; exact ⟨hv, rfl⟩
  | cons p ps ih =>
      intro v hrect hv horth
      have hrect' : RectAt n ps := fun x hx => hrect x (List.mem_cons_of_mem _ hx)
      have horth' : ∀ x ∈ ps, dotBit x w = false := fun x hx =>
        horth x (List.mem_cons_of_mem _ hx)
      have hp : p.length = n := hrect p List.mem_cons_self
      have hpw : dotBit p w = false := horth p List.mem_cons_self
      have hstep : (match leadIdx p with
            | none => v
            | some j => if v.getD j false then vec_xor v p else v).length = n ∧
          dotBit (match leadIdx p with
            | none => v
            | some j => if v.getD j false then vec_xor v p else v) w = dotBit v w := by
        cases leadIdx p with
        | none => exact ⟨hv, rfl⟩
        | some j =>
            by_cases hb : v.getD j false = true
            · show (if v.getD j false = true then vec_xor v p else v).length = n ∧
                dotBit (if v.getD j false = true then vec_xor v p else v) w = dotBit v w
              rw [ite_eq_left hb]
              refine ⟨by rw [vec_xor_length, hv, hp, Nat.min_self], ?_⟩
              rw [dotBit_vec_xor v p w (by rw [hv, hp]) (by rw [hv, hw]), hpw, Bool.xor_false]
            · show (if v.getD j false = true then vec_xor v p else v).length = n ∧
                dotBit (if v.getD j false = true then vec_xor v p else v) w = dotBit v w
              rw [ite_eq_right hb]
              exact ⟨hv, rfl⟩
      rw [reduceVec_cons]
      obtain ⟨hl, hd⟩ := ih _ hrect' hstep.1 horth'
      exact ⟨hl, hd.trans hstep.2⟩

/-- The pivots that `rowReduce` produces from rows annihilated by `w` have the rows' width and are
annihilated by `w`. -/
theorem rowReduce_orthogonal (n : Nat) (w : BoolVec) (hw : w.length = n) (mat : BoolMat)
    (hrect : RectAt n mat) (horth : ∀ r ∈ mat, dotBit r w = false) :
    RectAt n (rowReduce mat) ∧ ∀ p ∈ rowReduce mat, dotBit p w = false := by
  have key : ∀ (rows acc : BoolMat), RectAt n rows → (∀ r ∈ rows, dotBit r w = false) →
      RectAt n acc → (∀ p ∈ acc, dotBit p w = false) →
      RectAt n (rows.foldl (fun acc row =>
          let r := reduceVec acc row
          if r.any id then acc ++ [r] else acc) acc) ∧
      ∀ p ∈ rows.foldl (fun acc row =>
          let r := reduceVec acc row
          if r.any id then acc ++ [r] else acc) acc, dotBit p w = false := by
    intro rows
    induction rows with
    | nil => intro acc _ _ h1 h2; exact ⟨h1, h2⟩
    | cons row rest ih =>
        intro acc hrows horows hacc hoacc
        have hrow : row.length = n := hrows row List.mem_cons_self
        have hrw : dotBit row w = false := horows row List.mem_cons_self
        obtain ⟨hl, hd⟩ := reduceVec_dotBit n w hw acc row hacc hrow hoacc
        rw [List.foldl_cons]
        apply ih _ (fun x hx => hrows x (List.mem_cons_of_mem _ hx))
          (fun x hx => horows x (List.mem_cons_of_mem _ hx))
        · show RectAt n (if (reduceVec acc row).any id = true then acc ++ [reduceVec acc row]
            else acc)
          split
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hacc x hx
            · rw [List.mem_singleton.mp hx]; exact hl
          · exact hacc
        · show ∀ p ∈ (if (reduceVec acc row).any id = true then acc ++ [reduceVec acc row]
            else acc), dotBit p w = false
          split
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hoacc x hx
            · rw [List.mem_singleton.mp hx, hd]; exact hrw
          · exact hoacc
  exact key mat [] hrect horth (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil)

/-- **A separating functional settles the computed test.** If `w` annihilates every row of `mat`
and not `v`, then Gaussian elimination reports that `v` is outside the row space. -/
theorem inRowspace_eq_false_of_separated (n : Nat) {mat : BoolMat} {v w : BoolVec}
    (hrect : RectAt n mat) (hv : v.length = n) (hw : w.length = n)
    (horth : ∀ r ∈ mat, dotBit r w = false) (hvw : dotBit v w = true) :
    inRowspace mat v = false := by
  obtain ⟨hR, hO⟩ := rowReduce_orthogonal n w hw mat hrect horth
  obtain ⟨_, hd⟩ := reduceVec_dotBit n w hw (rowReduce mat) v hR hv hO
  cases h : inRowspace mat v with
  | false => rfl
  | true =>
      have hz : dotBit (reduceVec (rowReduce mat) v) w = false :=
        dotBit_eq_false_of_all_false _ w h
      rw [hd, hvw] at hz
      exact absurd hz (by decide)

/-- The same with the checkable witness `sepWitness`. -/
theorem inRowspace_eq_false_of_sepWitness (n : Nat) {mat : BoolMat} {v w : BoolVec}
    (hrect : RectAt n mat) (hv : v.length = n) (hw : w.length = n)
    (h : sepWitness mat v w = true) : inRowspace mat v = false := by
  have h' := (Bool.and_eq_true _ _).mp h
  refine inRowspace_eq_false_of_separated n hrect hv hw (fun r hr => ?_) h'.2
  have := (List.all_eq_true.mp h'.1) r hr
  simpa using this

/-! ## §7. The gate. -/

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
#verify_clean dotBit_eq_false_of_all_false
#verify_clean reduceVec_cons
#verify_clean reduceVec_dotBit
#verify_clean rowReduce_orthogonal
#verify_clean inRowspace_eq_false_of_separated
#verify_clean inRowspace_eq_false_of_sepWitness

end FormalRV.Framework.LDPC
