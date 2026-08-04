/-
  FormalRV/QEC/Codes/LiftedProduct/LPRingCss.lean — THE CSS CONDITION OF THE REAL CAIN–XU CODES.

  ## What this closes

  `FormalRV/QEC/Instances.lean:144,157` carried the note "css_condition for lp16/lp20/lp24/lpproc is
  an honest residue".  It was honest, and it was a residue: Lean did not know that ANY of the four
  codes transcribed from arXiv:2603.28627 is a CSS code.  Only `well_shaped` (row LENGTHS) had been
  proved parametrically, by `liftedProduct_well_shaped`.

  `LPCssCondition.lean:462-475` named the missing obligation `LPOverlapEven` and said
  `liftedProduct_css_condition` "is closed by exactly this and nothing else".  That theorem did not
  exist anywhere in the repo.  This module writes it, and discharges it at all four seeds.

  ## Why it is affordable — the monomial collapse

  §10 of `LPCssCondition` argues the cancellation is `2x = 0` and needs "the index bookkeeping that
  identifies the two blocks".  This module reaches the same conclusion by a cheaper route that needs
  no bookkeeping through `pKron`/`pHcat` at all.

  Every ring entry of `Hx` and `Hz` for `LP(A, A†)` with a MONOMIAL seed is a monomial or zero
  (`pKron` of monomials against `pIdent`'s `[0]`/`[]` stays monomial).  So:

    * a monomial circulant row is the indicator of ONE column, `(k+r) mod ℓ`  (`circulant_mono_row`);
    * two such columns collide exactly when their exponents differ by `r' − r`  (`exp_diff_iff`);
    * hence the overlap of an `Hx` lifted row with an `Hz` lifted row is the number of times the
      residue `r' − r` occurs in a list of EXPONENT DIFFERENCES, one entry per common-support ring
      column (`sum_overlap_eq_countP`).

  The CSS condition is therefore: every residue occurs an even number of times in that list.  That is
  `lpRingCssB`, and its cost depends on the SEED shape only — `15 × 34` for the processor seed,
  `21 × 58` for the three memory seeds — never on `ℓ` and never on `n`.  A GF(2)-side check would be
  `495 × 495` overlaps of `1122`-bit rows for `lpproc`, and `1911 × 1911` of `5278` bits for `lp24`;
  those are out of reach for the kernel.  The ring-side check runs in seconds.

  ## Scope, honestly

  * `liftedProduct_css_of_ringCss` binds every parameter (`ℓ`, `A`, `rA`, `nA`) and uses no `decide`.
  * The four instances discharge its hypothesis by `decide` on a CLOSED ring term.  That is the §11
    `ringRowsUniform` pattern exactly, and it is the only `decide` here.
  * NOT proved: that `lpRingCssB` holds for EVERY monomial seed.  That ∀-parameter statement is the
    `2x = 0` argument via `circMul_comm`, and it still needs the `pKron`/`pHcat` entry bookkeeping.
    What is proved here is that the four seeds the paper publishes satisfy it — which is what makes
    lp16, lp20, lp24 and lpproc CSS codes in Lean.
  * NOT proved: distance.  `d ≤ 20` and friends remain the paper's randomized BP-OSD upper bounds
    (main.tex:307), unverified here and everywhere else in this repo.
-/
import FormalRV.QEC.LPCssCondition
import FormalRV.QEC.Instances

namespace FormalRV.QEC.Algebraic

open FormalRV.Framework.LDPC

/-! ## §1. Modular arithmetic core. -/

private theorem mod_add_small (ℓ r u : Nat) (hr : r < ℓ) (hu : u < ℓ) :
    (u + r) % ℓ = if u + r < ℓ then u + r else u + r - ℓ := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_right_cancel_lt (ℓ r u e : Nat) (hr : r < ℓ) (hu : u < ℓ) (he : e < ℓ)
    (h : (u + r) % ℓ = (e + r) % ℓ) : u = e := by
  rw [mod_add_small ℓ r u hr hu, mod_add_small ℓ r e hr he] at h
  split_ifs at h <;> omega

/-- **The arithmetic core.**  For `s < ℓ` the circulant-row predicate `(s+ℓ-r)%ℓ = e` pins `s`
to the single column `(e+r)%ℓ`. -/
theorem shift_pins (ℓ e r s : Nat) (he : e < ℓ) (hr : r < ℓ) (hs : s < ℓ) :
    ((s + ℓ - r) % ℓ = e) ↔ (s = (e + r) % ℓ) := by
  constructor
  · intro h
    have : (e + r) % ℓ = s := by
      rw [← h, Nat.mod_add_mod, show (s + ℓ - r) + r = s + ℓ by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    exact this.symm
  · intro h
    subst h
    have hc : (e + r) % ℓ < ℓ := Nat.mod_lt _ (by omega)
    have hu : ((e + r) % ℓ + ℓ - r) % ℓ < ℓ := Nat.mod_lt _ (by omega)
    refine mod_add_right_cancel_lt ℓ r _ e hr hu he ?_
    rw [Nat.mod_add_mod, show ((e + r) % ℓ + ℓ - r) + r = (e + r) % ℓ + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hc]

/-- `range m` lists each value once, so an equality test fires exactly once below `m`. -/
theorem countP_range_eq_one : ∀ (m c : Nat), c < m →
    (List.range m).countP (fun s => decide (s = c)) = 1 := by
  intro m
  induction m with
  | zero => intro c hc; omega
  | succ p ih =>
      intro c hc
      rw [List.range_succ, List.countP_append]
      by_cases h : c = p
      · subst h
        have hz : (List.range c).countP (fun s => decide (s = c)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have : x < c := List.mem_range.mp hx
          simp only [decide_eq_true_eq]; omega
        rw [hz]; simp
      · have hcp : c < p := by omega
        rw [ih c hcp]
        have hne : ¬ (p = c) := fun e => h e.symm
        simp [hne]

/-! ## §2. Circulant rows of monomial / zero ring entries, in closed form. -/

/-- The `r`-th row of a MONOMIAL circulant is the indicator of the single column `(k+r) % ℓ`. -/
theorem circulant_mono_row (ℓ k r : Nat) (hk : k < ℓ) (hr : r < ℓ) :
    (circulant ℓ [k]).getD r [] = (List.range ℓ).map (fun s => decide (s = (k + r) % ℓ)) := by
  rw [circulant_getD_row ℓ [k] r hr, Nat.mod_eq_of_lt hr]
  apply List.map_congr_left
  intro s hs
  have hsl : s < ℓ := List.mem_range.mp hs
  simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact shift_pins ℓ k r s hk hr hsl

/-- The `r`-th row of the ZERO circulant is all-`false`. -/
theorem circulant_nil_row (ℓ r : Nat) (hr : r < ℓ) :
    (circulant ℓ []).getD r [] = (List.range ℓ).map (fun _ => false) := by
  rw [circulant_getD_row ℓ [] r hr]; rfl

/-! ## §3. The per-ring-column overlap, in closed form. -/

/-- **Monomial against monomial: the overlap is one bit, and it is an exponent equation.** -/
theorem overlap_mono_mono (ℓ e f r r' : Nat) (he : e < ℓ) (hf : f < ℓ) (hr : r < ℓ) (hr' : r' < ℓ) :
    (((circulant ℓ [e]).getD r []).zip ((circulant ℓ [f]).getD r' [])).countP
        (fun p => p.1 && p.2)
      = if (e + r) % ℓ = (f + r') % ℓ then 1 else 0 := by
  rw [circulant_mono_row ℓ e r he hr, circulant_mono_row ℓ f r' hf hr',
      List.zip_map', List.countP_map]
  simp only [Function.comp_def]
  by_cases h : (e + r) % ℓ = (f + r') % ℓ
  · rw [if_pos h]
    rw [List.countP_congr (q := fun s => decide (s = (e + r) % ℓ))
        (by intro s _; simp only [← h, Bool.and_self])]
    exact countP_range_eq_one ℓ _ (Nat.mod_lt _ (by omega))
  · rw [if_neg h, List.countP_eq_zero]
    intro s _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    omega

/-- A zero ring entry on the left contributes nothing. -/
theorem overlap_nil_left (ℓ : Nat) (g : Circ) (r r' : Nat) (hr : r < ℓ) :
    (((circulant ℓ []).getD r []).zip ((circulant ℓ g).getD r' [])).countP
        (fun p => p.1 && p.2) = 0 := by
  rw [circulant_nil_row ℓ r hr, List.countP_eq_zero]
  intro x hx
  have h1 := (List.of_mem_zip hx).1
  rw [List.mem_map] at h1
  obtain ⟨_, _, hfx⟩ := h1
  simp [← hfx]

/-- A zero ring entry on the right contributes nothing. -/
theorem overlap_nil_right (ℓ : Nat) (g : Circ) (r r' : Nat) (hr' : r' < ℓ) :
    (((circulant ℓ g).getD r []).zip ((circulant ℓ []).getD r' [])).countP
        (fun p => p.1 && p.2) = 0 := by
  rw [circulant_nil_row ℓ r' hr', List.countP_eq_zero]
  intro x hx
  have h2 := (List.of_mem_zip hx).2
  rw [List.mem_map] at h2
  obtain ⟨_, _, hfx⟩ := h2
  simp [← hfx]

/-! ## §4. The ring-level criterion: exponent differences. -/

/-- **The exponent equation is a DIFFERENCE equation.**  A monomial column fires for the row pair
`(r, r')` exactly when its own exponent difference equals `r' − r`.  This is what makes the
obligation `ℓ`-independent: `r, r'` enter only through one residue. -/
theorem exp_diff_iff (ℓ e f r r' : Nat) (he : e < ℓ) (hf : f < ℓ) (hr : r < ℓ) (hr' : r' < ℓ) :
    ((e + r) % ℓ = (f + r') % ℓ) ↔ ((e + ℓ - f) % ℓ = (r' + ℓ - r) % ℓ) := by
  rw [mod_add_small ℓ r e hr he, mod_add_small ℓ r' f hr' hf,
      subMod e f ℓ hf he, subMod r' r ℓ hr hr']
  split_ifs <;> omega

/-- The exponent difference at a ring column, when both entries are non-zero. -/
def coDiff (ℓ : Nat) (q : Circ × Circ) : Option Nat :=
  match q.1, q.2 with
  | e :: _, f :: _ => some ((e + ℓ - f) % ℓ)
  | _, _ => none

/-- The multiset (as a list) of exponent differences over the columns where an `Hx` ring row and an
`Hz` ring row are BOTH non-zero.  For `LP(A, A†)` this list has length 2 at every row pair — the two
blocks the `2x = 0` cancellation pairs off. -/
def coDiffs (ℓ : Nat) (u v : List Circ) : List Nat := (u.zip v).filterMap (coDiff ℓ)

/-- **★★★★★★ THE OVERLAP OF TWO LIFTED ROWS IS A COUNT IN THE EXPONENT-DIFFERENCE LIST.**

Combined with `overlap_liftRow`, this takes the CSS obligation off GF(2) entirely: the overlap of
row `(u, r)` of `Hx` with row `(v, r')` of `Hz` is the number of times the residue `r' − r` occurs
in `coDiffs ℓ u v` — a list with one entry per common-support RING column, independent of `ℓ`. -/
theorem sum_overlap_eq_countP (ℓ r r' : Nat) (hr : r < ℓ) (hr' : r' < ℓ) :
    ∀ (u v : List Circ), MonomialRow ℓ u → MonomialRow ℓ v →
      ((u.zip v).map (fun q =>
        (((circulant ℓ q.1).getD r []).zip ((circulant ℓ q.2).getD r' [])).countP
          (fun p => p.1 && p.2))).sum
        = (coDiffs ℓ u v).countP (fun d => decide (d = (r' + ℓ - r) % ℓ)) := by
  intro u
  induction u with
  | nil => intro v _ _; simp [coDiffs]
  | cons a u ih =>
      intro v hu hv
      cases v with
      | nil => simp [coDiffs]
      | cons b v =>
          have hau : MonomialRow ℓ u := fun e he => hu e (List.mem_cons_of_mem _ he)
          have hbv : MonomialRow ℓ v := fun e he => hv e (List.mem_cons_of_mem _ he)
          have ha := hu a (List.mem_cons_self ..)
          have hb := hv b (List.mem_cons_self ..)
          have hrec := ih v hau hbv
          simp only [coDiffs, List.zip_cons_cons, List.map_cons, List.sum_cons,
            List.filterMap_cons]
          rcases ha with rfl | ⟨e, he, rfl⟩
          · rw [overlap_nil_left ℓ b r r' hr]
            simpa [coDiff, coDiffs] using hrec
          · rcases hb with rfl | ⟨f, hf, rfl⟩
            · rw [overlap_nil_right ℓ [e] r r' hr']
              simpa [coDiff, coDiffs] using hrec
            · rw [overlap_mono_mono ℓ e f r r' he hf hr hr']
              simp only [coDiff, coDiffs, List.countP_cons] at hrec ⊢
              rw [hrec]
              by_cases h : (e + r) % ℓ = (f + r') % ℓ
              · rw [if_pos h,
                    if_pos (show decide ((e + ℓ - f) % ℓ = (r' + ℓ - r) % ℓ) = true by
                      simpa using (exp_diff_iff ℓ e f r r' he hf hr hr').mp h)]
                omega
              · rw [if_neg h,
                    if_neg (show ¬ (decide ((e + ℓ - f) % ℓ = (r' + ℓ - r) % ℓ) = true) by
                      simpa using fun hc => h ((exp_diff_iff ℓ e f r r' he hf hr hr').mpr hc))]
                omega

/-! ## §5. Even multiplicity of every residue. -/

/-- Every value occurring in `xs` occurs an even number of times. -/
def evenMultB (xs : List Nat) : Bool :=
  xs.all (fun m => (xs.countP (fun y => decide (y = m))) % 2 == 0)

/-- `evenMultB` gives evenness at EVERY residue, including those absent from the list (count 0). -/
theorem countP_even_of_evenMultB {xs : List Nat} (h : evenMultB xs = true) (c : Nat) :
    (xs.countP (fun y => decide (y = c))) % 2 = 0 := by
  by_cases hc : c ∈ xs
  · simpa using (List.all_eq_true.mp h) c hc
  · have hz : xs.countP (fun y => decide (y = c)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      simp only [decide_eq_true_eq]
      intro hxc
      exact hc (hxc ▸ hx)
    rw [hz]

/-! ## §6. The ring-level CSS checker and the bridge to `css_condition`. -/

/-- The `H_X` ring matrix of `LP(A, A†)` — definitionally the one `liftedProduct` lifts. -/
def lpRingHx (ℓ : Nat) (A : List (List Circ)) (rA nA : Nat) : List (List Circ) :=
  pHcat (pKron ℓ A (pIdent nA)) (pKron ℓ (pIdent rA) (pDagger ℓ A))

/-- The `H_Z` ring matrix of `LP(A, A†)`. -/
def lpRingHz (ℓ : Nat) (A : List (List Circ)) (rA nA : Nat) : List (List Circ) :=
  pHcat (pKron ℓ (pIdent nA) A) (pKron ℓ (pDagger ℓ A) (pIdent rA))

/-- **THE RING-LEVEL CSS CHECKER.**  Decidable, and its cost depends on the SEED shape
(`rA·nA × (rA²+nA²)` — `15 × 34` for the processor seed, `21 × 58` for the memory seeds), never on
`ℓ` and never on `n`.  That is what makes it evaluable at `n = 5278`. -/
def lpRingCssB (ℓ : Nat) (A : List (List Circ)) (rA nA : Nat) : Bool :=
  (lpRingHx ℓ A rA nA).all (fun u => monomialRowB ℓ u)
  && (lpRingHz ℓ A rA nA).all (fun v => monomialRowB ℓ v)
  && (lpRingHx ℓ A rA nA).all (fun u =>
        (lpRingHz ℓ A rA nA).all (fun v => evenMultB (coDiffs ℓ u v)))

/-- **★★★★★★ THE CSS CONDITION OF THE LIFTED PRODUCT, FROM A RING-LEVEL CHECK.**

This is the theorem `LPCssCondition`'s §10 named and did not have: `liftedProduct_css_condition`.
Everything expensive has been moved off GF(2).  The hypothesis is a Bool on the SEED's ring matrices;
the conclusion is the CSS condition of a code with `(rA²+nA²)·ℓ` qubits.  No `decide` here binds a
parameter — the `decide` happens later, at a closed seed, on the ring. -/
theorem liftedProduct_css_of_ringCss (ℓ : Nat) (A : List (List Circ)) (rA nA : Nat)
    (hA_rows : A.length = rA) (hA_cols : ∀ row ∈ A, row.length = nA)
    (h : lpRingCssB ℓ A rA nA = true) :
    (liftedProduct ℓ A rA nA).css_condition = true := by
  simp only [lpRingCssB, Bool.and_eq_true] at h
  obtain ⟨⟨hmx, hmz⟩, hev⟩ := h
  have hdag : ∀ brow ∈ pDagger ℓ A, brow.length = rA := fun brow hbrow => by
    rw [pDagger_row_length ℓ A brow hbrow, hA_rows]
  have hHx : ∀ row ∈ lpRingHx ℓ A rA nA, row.length = rA * rA + nA * nA := by
    have := pHcat_row_length (pKron ℓ A (pIdent nA)) (pKron ℓ (pIdent rA) (pDagger ℓ A))
      (nA * nA) (rA * rA)
      (pKron_row_length ℓ A (pIdent nA) nA nA hA_cols (pIdent_row_length nA))
      (pKron_row_length ℓ (pIdent rA) (pDagger ℓ A) rA rA (pIdent_row_length rA) hdag)
    intro row hrow; rw [this row hrow]; omega
  have hHz : ∀ row ∈ lpRingHz ℓ A rA nA, row.length = rA * rA + nA * nA := by
    have := pHcat_row_length (pKron ℓ (pIdent nA) A) (pKron ℓ (pDagger ℓ A) (pIdent rA))
      (nA * nA) (rA * rA)
      (pKron_row_length ℓ (pIdent nA) A nA nA (pIdent_row_length nA) hA_cols)
      (pKron_row_length ℓ (pDagger ℓ A) (pIdent rA) rA rA hdag (pIdent_row_length rA))
    intro row hrow; rw [this row hrow]; omega
  have hxeq : (liftedProduct ℓ A rA nA).hx = liftMat ℓ (lpRingHx ℓ A rA nA) := rfl
  have hzeq : (liftedProduct ℓ A rA nA).hz = liftMat ℓ (lpRingHz ℓ A rA nA) := rfl
  unfold CSSCode.css_condition orthogonal
  rw [hxeq, hzeq, List.all_eq_true]
  intro ra hra
  rw [List.all_eq_true]
  intro rb hrb
  rw [mem_liftMat] at hra hrb
  obtain ⟨u, hu, r, hr, rfl⟩ := hra
  obtain ⟨v, hv, r', hr', rfl⟩ := hrb
  simp only [Bool.not_eq_true']
  apply dotBit_eq_false_of_even
  rw [overlap_liftRow ℓ u v r r' hr hr' (by rw [hHx u hu, hHz v hv]),
      sum_overlap_eq_countP ℓ r r' hr hr' u v
        (monomialRow_of_B ℓ u ((List.all_eq_true.mp hmx) u hu))
        (monomialRow_of_B ℓ v ((List.all_eq_true.mp hmz) v hv))]
  exact countP_even_of_evenMultB ((List.all_eq_true.mp ((List.all_eq_true.mp hev) u hu)) v hv) _

/-! ## §7. Discharging the NAMED residue `LPOverlapEven`. -/

/-- `getD` off the end yields `[]`; otherwise it is a member.  Needed because `LPOverlapEven`
quantifies over UNBOUNDED indices while the checker ranges over the list. -/
theorem getD_mem_or_nil (L : List (List Circ)) (i : Nat) :
    L.getD i [] ∈ L ∨ L.getD i [] = [] := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[i]? with
  | none => exact Or.inr rfl
  | some x => exact Or.inl (by simpa using List.mem_of_getElem? h)

/-- **The residue `LPCssCondition.lean:470` named, discharged from the ring check.** -/
theorem lpOverlapEven_of_ringCss (ℓ : Nat) (A : List (List Circ)) (rA nA : Nat)
    (h : lpRingCssB ℓ A rA nA = true) : LPOverlapEven ℓ A rA nA := by
  simp only [lpRingCssB, Bool.and_eq_true] at h
  obtain ⟨⟨hmx, hmz⟩, hev⟩ := h
  intro i j r r' hr hr'
  show ((((lpRingHx ℓ A rA nA).getD i []).zip ((lpRingHz ℓ A rA nA).getD j [])).map
      (fun q => (((circulant ℓ q.1).getD r []).zip
        ((circulant ℓ q.2).getD r' [])).countP (fun p => p.1 && p.2))).sum % 2 = 0
  rcases getD_mem_or_nil (lpRingHx ℓ A rA nA) i with hu | hu
  · rcases getD_mem_or_nil (lpRingHz ℓ A rA nA) j with hv | hv
    · rw [sum_overlap_eq_countP ℓ r r' hr hr' _ _
            (monomialRow_of_B ℓ _ ((List.all_eq_true.mp hmx) _ hu))
            (monomialRow_of_B ℓ _ ((List.all_eq_true.mp hmz) _ hv))]
      exact countP_even_of_evenMultB ((List.all_eq_true.mp ((List.all_eq_true.mp hev) _ hu)) _ hv) _
    · rw [hv]; simp
  · rw [hu]; simp

/-! ## §8. THE FOUR REAL CODES ARE CSS CODES.

Each `decide` below is on a CLOSED ring term of the seed's shape.  Measured kernel cost on this
machine: `lpproc` ≈ 15 s, `lp16` ≈ 35 s, `lp20` + `lp24` ≈ 2 min together. -/

open FormalRV.QEC.Instances

set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

theorem lpproc_ringCss : lpRingCssB 33 A_lpproc 3 5 = true := by decide
theorem lp16_ringCss : lpRingCssB 45 A_lp16 3 7 = true := by decide
theorem lp20_ringCss : lpRingCssB 75 A_lp20 3 7 = true := by decide
theorem lp24_ringCss : lpRingCssB 91 A_lp24 3 7 = true := by decide

/-- **★★★★★★ `lpproc = [[1122, 148]]` IS A CSS CODE.**  The paper's processor block — the one
surgeries actually run on. -/
theorem lpproc_css_condition : lpproc.css_condition = true :=
  liftedProduct_css_of_ringCss 33 A_lpproc 3 5 (by decide) (by decide) lpproc_ringCss

/-- **★★★★★★ `lp16 = [[2610, 744]]` IS A CSS CODE.** -/
theorem lp16_css_condition : lp16.css_condition = true :=
  liftedProduct_css_of_ringCss 45 A_lp16 3 7 (by decide) (by decide) lp16_ringCss

/-- **★★★★★★ `lp20 = [[4350, 1224]]` IS A CSS CODE.** -/
theorem lp20_css_condition : lp20.css_condition = true :=
  liftedProduct_css_of_ringCss 75 A_lp20 3 7 (by decide) (by decide) lp20_ringCss

/-- **★★★★★★ `lp24 = [[5278, 1480]]` IS A CSS CODE.**  The paper's largest memory block. -/
theorem lp24_css_condition : lp24.css_condition = true :=
  liftedProduct_css_of_ringCss 91 A_lp24 3 7 (by decide) (by decide) lp24_ringCss

/-- **AND THEREFORE ALL FOUR ARE `valid` CSS CODES** — `well_shaped && css_condition`.  The
`well_shaped` half is `liftedProduct_well_shaped`'s parametric result; this supplies the half that
was missing.  No `native_decide`, and no `decide` on anything of size `n`. -/
theorem lp_corpus_valid :
    lpproc.valid = true ∧ lp16.valid = true ∧ lp20.valid = true ∧ lp24.valid = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [CSSCode.valid, Bool.and_eq_true]
  · exact ⟨liftedProduct_well_shaped 33 A_lpproc 3 5 (by decide) (by decide), lpproc_css_condition⟩
  · exact ⟨liftedProduct_well_shaped 45 A_lp16 3 7 (by decide) (by decide), lp16_css_condition⟩
  · exact ⟨liftedProduct_well_shaped 75 A_lp20 3 7 (by decide) (by decide), lp20_css_condition⟩
  · exact ⟨liftedProduct_well_shaped 91 A_lp24 3 7 (by decide) (by decide), lp24_css_condition⟩

/-! ## §9. NON-VACUITY AND ATTRIBUTION CONTROLS.

A checker that never rejects has never checked anything, and a cancellation over an EMPTY column set
is not a cancellation.  These pin both. -/

/-- The `evenMultB` clause really rejects: an odd multiplicity is refused. -/
theorem evenMultB_rejects_odd : evenMultB [7, 2, 7, 2, 5] = false := by decide

/-- The monomial clause really rejects: a BINOMIAL seed entry fails the checker, so `lpRingCssB` is
not constant-`true`. -/
theorem lpRingCssB_rejects_binomial_seed : lpRingCssB 3 [[[0, 1], [1]]] 1 2 = false := by decide

/-- **THE CANCELLATION IS OVER A NON-EMPTY COLUMN SET.**  At the processor seed's first row pair the
exponent-difference list has length exactly `2` — the two blocks of `Hx · Hz†` that the `2x = 0`
argument pairs off.  Without this, "every residue occurs an even number of times" would be satisfied
by occurring zero times, and the CSS proof would be about nothing. -/
theorem lpproc_coDiffs_length_two :
    (coDiffs 33 ((lpRingHx 33 A_lpproc 3 5).getD 0 [])
                ((lpRingHz 33 A_lpproc 3 5).getD 0 [])).length = 2 := by decide

/-- The same at `lp24`, the largest code. -/
theorem lp24_coDiffs_length_two :
    (coDiffs 91 ((lpRingHx 91 A_lp24 3 7).getD 0 [])
                ((lpRingHz 91 A_lp24 3 7).getD 0 [])).length = 2 := by decide

/-- The ring matrices really are the small objects claimed: `15 × 34` at the processor seed. -/
theorem lpproc_ring_shape :
    (lpRingHx 33 A_lpproc 3 5).length = 15
    ∧ ((lpRingHx 33 A_lpproc 3 5).getD 0 []).length = 34 := by decide

/-- And `21 × 58` at the memory seeds — the SAME shape for `ℓ = 45, 75, 91`, which is why the check
costs the same at `n = 5278` as at `n = 2610`. -/
theorem lp24_ring_shape :
    (lpRingHx 91 A_lp24 3 7).length = 21
    ∧ ((lpRingHx 91 A_lp24 3 7).getD 0 []).length = 58 := by decide

/-! ## §10. Proof gate. -/

#verify_clean shift_pins
#verify_clean countP_range_eq_one
#verify_clean circulant_mono_row
#verify_clean circulant_nil_row
#verify_clean overlap_mono_mono
#verify_clean overlap_nil_left
#verify_clean overlap_nil_right
#verify_clean exp_diff_iff
#verify_clean sum_overlap_eq_countP
#verify_clean countP_even_of_evenMultB
#verify_clean liftedProduct_css_of_ringCss
#verify_clean getD_mem_or_nil
#verify_clean lpOverlapEven_of_ringCss
#verify_clean lpproc_ringCss
#verify_clean lp16_ringCss
#verify_clean lp20_ringCss
#verify_clean lp24_ringCss
#verify_clean lpproc_css_condition
#verify_clean lp16_css_condition
#verify_clean lp20_css_condition
#verify_clean lp24_css_condition
#verify_clean lp_corpus_valid
#verify_clean evenMultB_rejects_odd
#verify_clean lpRingCssB_rejects_binomial_seed
#verify_clean lpproc_coDiffs_length_two
#verify_clean lp24_coDiffs_length_two
#verify_clean lpproc_ring_shape
#verify_clean lp24_ring_shape

end FormalRV.QEC.Algebraic
