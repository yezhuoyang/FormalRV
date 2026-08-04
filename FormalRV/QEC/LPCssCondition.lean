/-
  FormalRV.QEC.LPCssCondition — toward a PARAMETRIC (native-free) proof that the lifted-
  product LP codes (lp16/lp20) satisfy the CSS condition `H_X H_Z^T = 0`.

  Track (b) of the validity programme: the strengthened verifier's no-native acceptance
  forbids `decide`/`native_decide` on the 2610/4350-column matrices, so `code.valid`
  (= well_shaped ∧ css_condition) must be proven algebraically.  The CSS cancellation of the
  lifted product rests on ONE structural fact — the GF(2) transpose of a lifted circulant
  block equals the lift of the ring conjugate:

      circulant ℓ (circDagger ℓ p) = transpose (circulant ℓ p) ℓ

  currently only `decide`-verified on instances.  This file proves it GENERICALLY (for
  reduced exponent supports `p`, which the real seeds satisfy), via the modular-negation
  bijection `e ↦ (ℓ−e) mod ℓ`.

  ## ★★★★★★ §10 — WHY THE CANCELLATION NEEDS NO CONVOLUTION MACHINERY

  `css_condition` is `∀ hxrow hzrow, dotBit hxrow hzrow = false`, and `dotBit` is the PARITY of
  the overlap count.  So the entire condition is one arithmetic fact: **the overlap of two
  lifted rows is even.**

  §10 proves the decomposition that makes that fact reachable: a lifted row is a concatenation
  of `ℓ`-wide circulant rows, so the overlap of two lifted rows is the SUM of the
  per-ring-column overlaps (`overlap_liftRow`).  That moves the statement off `n` GF(2) columns
  (2610–5278) and onto `rA · nA` RING columns (21, or 15 for the processor seed) — the
  difference between an obligation algebra can discharge and one it cannot.

  And the cancellation itself is then elementary.  For `Hx = [A ⊗ I | I ⊗ A†]` against
  `Hz = [I ⊗ A | A† ⊗ I]`, the two halves contribute `A[a][s]·(A[t][u])†` and
  `(A[t][u])†·A[a][s]` — the SAME ring element, since `circMul` is commutative (§4).  Two equal
  contributions sum to zero in characteristic 2.  The cancellation is `2x = 0`; no convolution
  coefficient is ever needed.

  ⚠ **WHAT REMAINS, AS A NAMED OBJECT.**  `LPOverlapEven` (§10) is that per-ring-column sum
  being even, stated with a type rather than as a sentence in this header.  Discharging it is
  index bookkeeping through `pKron`/`pHcat` (for which §6's `getElem?_flatMap_uniform` and §7's
  `liftMat_entry` are the tools) — arithmetic on the seed, not on the code.

  ⚠ NOTHING HERE IS SIZE-DEPENDENT.  Every theorem binds `ℓ` and the seed, so each holds at
  `n = 5278` exactly as at `n = 15`.  That is the point: `decide` is out of reach at the paper's
  scale and `native_decide` is forbidden, so the only route is algebra that does not compute.

  Needs `Mathlib.Tactic.SplitIfs`.  No `sorry`, no `axiom`, no `native_decide`.
-/

import FormalRV.QEC.FrontendAlgebraic
import FormalRV.Verifier.ProofGate
import Mathlib.Tactic.SplitIfs

namespace FormalRV.QEC.Algebraic

open FormalRV.Framework.LDPC

/-! ## §1. Modular reductions (so `omega` can finish — variable modulus is nonlinear) -/

/-- `(a + ℓ − b) mod ℓ` for `a, b < ℓ`: `a − b` if `b ≤ a`, else `a + ℓ − b`. -/
theorem subMod (a b ℓ : Nat) (hb : b < ℓ) (ha : a < ℓ) :
    (a + ℓ - b) % ℓ = if b ≤ a then a - b else a + ℓ - b := by
  by_cases h : b ≤ a
  · rw [if_pos h]
    have : a + ℓ - b = (a - b) + ℓ := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega)]

/-- `(ℓ − e) mod ℓ` for `e < ℓ`: `0` if `e = 0`, else `ℓ − e` (modular negation). -/
theorem negMod (e ℓ : Nat) (he : e < ℓ) : (ℓ - e) % ℓ = if e = 0 then 0 else ℓ - e := by
  by_cases h : e = 0
  · subst h; simp
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega)]

/-! ## §2. The conjugate-membership bijection -/

/-- **Entrywise core of the conjugate-transpose identity.**  For reduced `p` (entries `< ℓ`)
    and `i, j < ℓ`, the conjugated support contains the `(i,j)`-circulant offset iff the
    original support contains the transposed `(j,i)` offset — the modular-negation bijection
    `e ↦ (ℓ−e) mod ℓ`. -/
theorem dagger_contains (ℓ : Nat) (p : Circ) (hp : ∀ e ∈ p, e < ℓ)
    (i j : Nat) (hi : i < ℓ) (hj : j < ℓ) :
    (circDagger ℓ p).contains ((j + ℓ - i % ℓ) % ℓ) = p.contains ((i + ℓ - j % ℓ) % ℓ) := by
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  have q2lt : (i + ℓ - j) % ℓ < ℓ := Nat.mod_lt _ (by omega)
  have feq : ∀ e, e < ℓ → ((ℓ - e) % ℓ = (j + ℓ - i) % ℓ ↔ e = (i + ℓ - j) % ℓ) := by
    intro e he
    rw [negMod e ℓ he, subMod j i ℓ hi hj, subMod i j ℓ hj hi]
    split_ifs <;> omega
  unfold circDagger
  simp only [List.contains_eq_mem, decide_eq_decide, List.mem_map]
  constructor
  · rintro ⟨e, hep, hfe⟩
    have hel := hp e hep
    rw [Nat.mod_eq_of_lt hel] at hfe
    rw [← (feq e hel).mp hfe]; exact hep
  · intro hmem
    exact ⟨(i + ℓ - j) % ℓ, hmem, by rw [Nat.mod_eq_of_lt q2lt]; exact (feq _ q2lt).mpr rfl⟩

/-! ## §3. The matrix-level conjugate-transpose identity -/

/-- `getD` of a mapped range at an in-bounds index. -/
private theorem map_range_getD {α : Type _} (n i : Nat) (f : Nat → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- **The GF(2) transpose of a lifted circulant equals the lift of the ring conjugate**
    (`circulant ℓ (circDagger ℓ p) = transpose (circulant ℓ p) ℓ`), GENERICALLY for reduced
    `p`.  This is the cancellation fact behind the lifted-product CSS condition; previously
    only `decide`-verified on instances. -/
theorem circulant_circDagger_eq_transpose (ℓ : Nat) (p : Circ) (hp : ∀ e ∈ p, e < ℓ) :
    circulant ℓ (circDagger ℓ p) = transpose (circulant ℓ p) ℓ := by
  unfold circulant transpose
  apply List.map_congr_left
  intro i hi_mem
  have hi : i < ℓ := List.mem_range.mp hi_mem
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj_mem
  have hj : j < ℓ := List.mem_range.mp hj_mem
  show (circDagger ℓ p).contains ((j + ℓ - i % ℓ) % ℓ)
      = ((List.range ℓ).map (fun j' => p.contains ((j' + ℓ - j % ℓ) % ℓ))).getD i false
  rw [map_range_getD ℓ i _ false hi]
  exact dagger_contains ℓ p hp i j hi hj

/-! ## §4. Commutativity of the ring multiplication `circMul` (for the CSS cancellation) -/

/-- Sum of a pointwise-added map splits. -/
private theorem sum_map_add (l : List Nat) (A B : Nat → Nat) :
    (l.map (fun x => A x + B x)).sum = (l.map A).sum + (l.map B).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- `countP` as a sum of `0/1` indicators. -/
private theorem countP_eq_sum_ite (q : List Nat) (P : Nat → Bool) :
    q.countP P = (q.map (fun j => if P j then 1 else 0)).sum := by
  induction q with
  | nil => simp
  | cons a as ih => simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]; omega

/-- **Fubini for `countP` over a product**: the double count is symmetric in the two lists. -/
private theorem sum_countP_swap (p q : List Nat) (g : Nat → Nat → Bool) :
    (p.map (fun i => q.countP (fun j => g i j))).sum
      = (q.map (fun j => p.countP (fun i => g i j))).sum := by
  induction p with
  | nil =>
      simp only [List.map_nil, List.sum_nil, List.countP_nil]
      induction q with
      | nil => rfl
      | cons a as ihq => simp only [List.map_cons, List.sum_cons]; omega
  | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
      rw [sum_map_add q (fun j => is.countP (fun i' => g i' j)) (fun j => if g i j then 1 else 0)]
      rw [← countP_eq_sum_ite q (fun j => g i j)]; omega

/-- **The ring `R = F₂[x]/(xˡ+1)` is COMMUTATIVE**: `circMul ℓ p q = circMul ℓ q p`.  The
    multiset of pairwise-sum exponents is symmetric (`i + j = j + i`), so each residue's
    odd-multiplicity test agrees — by `filter_congr` + the Fubini swap.  This is the
    commutativity behind the lifted-product CSS cancellation `A⊗A† + A⊗A† = 0`. -/
theorem circMul_comm (ℓ : Nat) (p q : Circ) : circMul ℓ p q = circMul ℓ q p := by
  unfold circMul
  apply List.filter_congr
  intro e _
  have key : (p.flatMap (fun i => q.map (fun j => (i + j) % ℓ))).countP (fun x => x = e)
           = (q.flatMap (fun j => p.map (fun i => (j + i) % ℓ))).countP (fun x => x = e) := by
    rw [List.countP_flatMap, List.countP_flatMap]
    simp only [Function.comp_def, List.countP_map]
    rw [sum_countP_swap p q (fun i j => decide ((i + j) % ℓ = e))]
    congr 1
    apply List.map_congr_left
    intro j _
    congr 1
    funext i
    rw [Nat.add_comm]
  rw [key]

/-! ## §5. Shape of `liftMat` (rows are `(#cols)·ℓ` wide) — toward `well_shaped` + transpose -/

/-- Sum of a constant-`a` replicate. -/
private theorem sum_replicate (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

/-- A circulant's `r`-th row (for `r < ℓ`) has length `ℓ` (the matrix is `ℓ×ℓ`). -/
theorem circulant_row_length (ℓ : Nat) (e : Circ) (r : Nat) (hr : r < ℓ) :
    ((circulant ℓ e).getD r []).length = ℓ := by
  unfold circulant
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]; simp

/-- One lifted row of a polynomial row `pr` (the `r`-th rows of its circulant blocks,
    concatenated) has length `(#blocks)·ℓ = pr.length·ℓ`. -/
theorem liftRow_length (ℓ : Nat) (pr : List Circ) (r : Nat) (hr : r < ℓ) :
    ((pr.map (fun e => circulant ℓ e)).flatMap (fun blk => blk.getD r [])).length
      = pr.length * ℓ := by
  rw [List.length_flatMap, List.map_map,
      show (fun blk => (blk.getD r []).length) ∘ (fun e => circulant ℓ e) = (fun _ => ℓ) from
        by funext e; exact circulant_row_length ℓ e r hr,
      List.map_const', sum_replicate]

/-- **Every row of `liftMat ℓ A` has length `C·ℓ`** when `A` is rectangular with `C`
    columns — the shape invariant feeding `well_shaped` for the lifted product, and the
    block decomposition needed for the transpose homomorphism. -/
theorem liftMat_row_length (ℓ : Nat) (A : List (List Circ)) (C : Nat)
    (hrect : ∀ pr ∈ A, pr.length = C) :
    ∀ row ∈ liftMat ℓ A, row.length = C * ℓ := by
  intro row hrow
  unfold liftMat at hrow
  rw [List.mem_flatMap] at hrow
  obtain ⟨pr, hpr, hrow2⟩ := hrow
  rw [List.mem_map] at hrow2
  obtain ⟨r, hr, rfl⟩ := hrow2
  rw [List.mem_range] at hr
  rw [liftRow_length ℓ pr r hr, hrect pr hpr]

/-! ## §6. Uniform-block indexing (the crux of the transpose homomorphism)

    `liftMat` and its rows are `flatMap`s of UNIFORM-length-`ℓ` blocks.  Indexing such a
    `flatMap` at position `b·ℓ+s` lands in block `b`, offset `s`.  Used at BOTH nesting
    levels (the outer poly-row `flatMap`, and the inner circulant-block-row `flatMap`). -/

/-- **Uniform-block `getElem?`**: for `f` producing length-`ℓ` lists and `s < ℓ`, the
    `(b·ℓ+s)`-th element of `l.flatMap f` is the `s`-th element of `f`(the `b`-th block).
    By induction over `l`, using the append `getElem?` lemmas. -/
theorem getElem?_flatMap_uniform {α β : Type} (f : α → List β) (ℓ : Nat) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = ℓ) →
      ∀ (b s : Nat) (a : α), s < ℓ → l[b]? = some a →
        (l.flatMap f)[b * ℓ + s]? = (f a)[s]? := by
  intro l
  induction l with
  | nil => intro _ b s a _ hget; simp at hget
  | cons blk rest ih =>
    intro huni b s a hs hget
    have hblk : (f blk).length = ℓ := huni blk (List.mem_cons_self ..)
    rw [List.flatMap_cons]
    cases b with
    | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [List.getElem?_append_left (by rw [hblk]; exact hs)]
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        rw [hget]
    | succ b' =>
        have hidx : (b' + 1) * ℓ + s = (f blk).length + (b' * ℓ + s) := by
          rw [hblk, Nat.succ_mul]; omega
        rw [hidx, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        have hrest : ∀ x ∈ rest, (f x).length = ℓ := fun x hx => huni x (List.mem_cons_of_mem _ hx)
        rw [List.getElem?_cons_succ] at hget
        exact ih hrest b' s a hs hget

/-! ## §7. Entry access into `liftMat` (the bridge for the transpose homomorphism) -/

/-- **The `(a·ℓ+r, b·ℓ+s)` entry of `liftMat ℓ A` is `circulant(A[a][b])[r][s]`** — the
    block `(a,b)` is the `ℓ×ℓ` circulant of the ring entry `A[a][b]`, read at `(r,s)`.
    Proved by decomposing both flatMap levels with `getElem?_flatMap_uniform`.  This is the
    bridge that turns the transpose homomorphism into a per-entry application of
    `circulant_circDagger_eq_transpose`. -/
theorem liftMat_entry (ℓ : Nat) (A : List (List Circ)) (C : Nat)
    (hrect : ∀ pr ∈ A, pr.length = C)
    (a r b s : Nat) (ha : a < A.length) (hr : r < ℓ) (hb : b < C) (hs : s < ℓ) :
    ((liftMat ℓ A)[a * ℓ + r]?.getD []).getD (b * ℓ + s) false
      = ((circulant ℓ ((A[a]?.getD []).getD b [])).getD r []).getD s false := by
  have hpra : A[a]? = some (A[a]?.getD []) := by rw [List.getElem?_eq_getElem ha]; rfl
  have houter : (liftMat ℓ A)[a * ℓ + r]?
      = ((List.range ℓ).map (fun r' =>
          ((A[a]?.getD []).map (fun e => circulant ℓ e)).flatMap (fun blk => blk.getD r' [])))[r]? := by
    unfold liftMat
    exact getElem?_flatMap_uniform _ ℓ A (by intro pr _; simp) a r (A[a]?.getD []) hr hpra
  rw [houter, List.getElem?_map, List.getElem?_range hr]
  simp only [Option.map_some, Option.getD_some]
  have hcirc : ∀ blk ∈ (A[a]?.getD []).map (fun e => circulant ℓ e), (blk.getD r []).length = ℓ := by
    intro blk hblk; rw [List.mem_map] at hblk; obtain ⟨e, _, rfl⟩ := hblk
    exact circulant_row_length ℓ e r hr
  have hmem : A[a]?.getD [] ∈ A := by
    have he : A[a]?.getD [] = A[a] := by rw [List.getElem?_eq_getElem ha]; rfl
    rw [he]; exact List.getElem_mem ha
  have hbC : b < (A[a]?.getD []).length := by rw [hrect _ hmem]; exact hb
  have hblkget : ((A[a]?.getD []).map (fun e => circulant ℓ e))[b]?
      = some (circulant ℓ ((A[a]?.getD []).getD b [])) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hbC]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbC]
  have hinner := getElem?_flatMap_uniform (fun blk => blk.getD r []) ℓ
    ((A[a]?.getD []).map (fun e => circulant ℓ e)) hcirc b s _ hs hblkget
  rw [List.getD_eq_getElem?_getD, hinner]
  simp [List.getD_eq_getElem?_getD]

/-! ## §8. `well_shaped` for the lifted product (the other half of `code.valid`) -/

/-- A `pKron` row has length `(#cols A)·(#cols B)` for rectangular `A`, `B`. -/
theorem pKron_row_length (ℓ : Nat) (A B : List (List Circ)) (cA cB : Nat)
    (hA : ∀ arow ∈ A, arow.length = cA) (hB : ∀ brow ∈ B, brow.length = cB) :
    ∀ row ∈ pKron ℓ A B, row.length = cA * cB := by
  intro row hrow; unfold pKron at hrow; rw [List.mem_flatMap] at hrow
  obtain ⟨arow, harow, hrow2⟩ := hrow; rw [List.mem_map] at hrow2
  obtain ⟨brow, hbrow, rfl⟩ := hrow2
  rw [List.length_flatMap,
      show (fun a => (List.map (fun b => circMul ℓ a b) brow).length) = (fun _ => cB) from by
        funext a; rw [List.length_map]; exact hB brow hbrow,
      List.map_const',
      show (List.replicate arow.length cB).sum = arow.length * cB from by
        induction arow.length with
        | zero => simp
        | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega,
      hA arow harow]

/-- A `pHcat` row has length `cL + cR` for rectangular sides. -/
theorem pHcat_row_length (L R : List (List Circ)) (cL cR : Nat)
    (hL : ∀ row ∈ L, row.length = cL) (hR : ∀ row ∈ R, row.length = cR) :
    ∀ row ∈ pHcat L R, row.length = cL + cR := by
  intro row hrow; unfold pHcat at hrow; rw [List.mem_iff_getElem] at hrow
  obtain ⟨i, hi, rfl⟩ := hrow
  rw [List.getElem_zipWith, List.length_append, hL _ (List.getElem_mem _), hR _ (List.getElem_mem _)]

/-- Each `pIdent n` row has length `n`. -/
theorem pIdent_row_length (n : Nat) : ∀ row ∈ pIdent n, row.length = n := by
  intro row hrow; unfold pIdent at hrow; rw [List.mem_map] at hrow; obtain ⟨i, _, rfl⟩ := hrow; simp

/-- Each `pDagger ℓ A` row has length `A.length` (the conjugate transpose flips dimensions). -/
theorem pDagger_row_length (ℓ : Nat) (A : List (List Circ)) :
    ∀ row ∈ pDagger ℓ A, row.length = A.length := by
  intro row hrow; unfold pDagger at hrow; rw [List.mem_map] at hrow; obtain ⟨j, _, rfl⟩ := hrow; simp

/-- A matrix whose every row has length `n` passes `matrix_has_n_cols`. -/
theorem matrix_has_n_cols_of (M : BoolMat) (n : Nat) (h : ∀ row ∈ M, row.length = n) :
    matrix_has_n_cols M n = true := by
  unfold matrix_has_n_cols; rw [List.all_eq_true]
  intro row hrow; rw [decide_eq_true_eq]; exact h row hrow

/-- **`well_shaped` for the lifted product `LP(A, A†)`, PARAMETRICALLY** (native-free).  Every
    `H_X`/`H_Z` row has length `n = (rA² + nA²)·ℓ`: both check matrices are `liftMat` of a
    `pHcat` of two `pKron`s with column counts `nA·nA` and `rA·rA`, and `liftMat_row_length`
    multiplies by `ℓ`.  This is the first half of `code.valid` for lp16/lp20, with NO
    `decide`/`native_decide` at the 2610/4350-column scale. -/
theorem liftedProduct_well_shaped (ℓ : Nat) (A : List (List Circ)) (rA nA : Nat)
    (hA_rows : A.length = rA) (hA_cols : ∀ row ∈ A, row.length = nA) :
    (liftedProduct ℓ A rA nA).well_shaped = true := by
  have hdag : ∀ brow ∈ pDagger ℓ A, brow.length = rA := fun brow hbrow => by
    rw [pDagger_row_length ℓ A brow hbrow, hA_rows]
  have key : ∀ (P : List (List Circ)), (∀ row ∈ P, row.length = rA * rA + nA * nA) →
      ∀ row ∈ liftMat ℓ P, row.length = (rA * rA + nA * nA) * ℓ :=
    fun P hP => liftMat_row_length ℓ P (rA * rA + nA * nA) hP
  have hHx : ∀ row ∈ pHcat (pKron ℓ A (pIdent nA)) (pKron ℓ (pIdent rA) (pDagger ℓ A)),
      row.length = rA * rA + nA * nA := by
    have := pHcat_row_length (pKron ℓ A (pIdent nA)) (pKron ℓ (pIdent rA) (pDagger ℓ A))
      (nA * nA) (rA * rA)
      (pKron_row_length ℓ A (pIdent nA) nA nA hA_cols (pIdent_row_length nA))
      (pKron_row_length ℓ (pIdent rA) (pDagger ℓ A) rA rA (pIdent_row_length rA) hdag)
    intro row hrow; rw [this row hrow]; omega
  have hHz : ∀ row ∈ pHcat (pKron ℓ (pIdent nA) A) (pKron ℓ (pDagger ℓ A) (pIdent rA)),
      row.length = rA * rA + nA * nA := by
    have := pHcat_row_length (pKron ℓ (pIdent nA) A) (pKron ℓ (pDagger ℓ A) (pIdent rA))
      (nA * nA) (rA * rA)
      (pKron_row_length ℓ (pIdent nA) A nA nA (pIdent_row_length nA) hA_cols)
      (pKron_row_length ℓ (pDagger ℓ A) (pIdent rA) rA rA hdag (pIdent_row_length rA))
    intro row hrow; rw [this row hrow]; omega
  unfold liftedProduct CSSCode.well_shaped
  rw [matrix_has_n_cols_of _ _ (key _ hHx), matrix_has_n_cols_of _ _ (key _ hHz)]
  rfl

/-! ## §9. Circulant rows and their overlap (toward the css `orthogonal` cancellation)

    The css condition is `∀ hxrow hzrow, dotBit hxrow hzrow = false`.  Via `liftMat_entry`
    each lifted-row overlap decomposes into overlaps of CIRCULANT rows, and a circulant-row
    overlap is a `circMul` convolution coefficient — which the ring cancellation
    `pHx·pDagger(pHz) = 0` (fed by `circMul_comm`) annihilates.  These are the first steps. -/

/-- The explicit `r`-th row of `circulant ℓ p` (`r < ℓ`): `s ↦ p.contains((s+ℓ−r) mod ℓ)`. -/
theorem circulant_getD_row (ℓ : Nat) (p : Circ) (r : Nat) (hr : r < ℓ) :
    (circulant ℓ p).getD r [] = (List.range ℓ).map (fun s => p.contains ((s + ℓ - r % ℓ) % ℓ)) := by
  unfold circulant
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]; rfl

/-- The GF(2) overlap count of two circulant rows is the number of columns `s` where both
    circulants are set — `#{s < ℓ : (s−r)∈p ∧ (s−r')∈q}`.  (The next step rewrites this count
    as a `circMul ℓ p (circDagger ℓ q)` convolution coefficient via the `s ↦ (s−r)` bijection.) -/
theorem circulant_rows_zip (ℓ : Nat) (p q : Circ) (r r' : Nat) (hr : r < ℓ) (hr' : r' < ℓ) :
    (((circulant ℓ p).getD r []).zip ((circulant ℓ q).getD r' [])).countP (fun x => x.1 && x.2)
      = ((List.range ℓ).filter
          (fun s => p.contains ((s + ℓ - r) % ℓ) && q.contains ((s + ℓ - r') % ℓ))).length := by
  rw [circulant_getD_row ℓ p r hr, circulant_getD_row ℓ q r' hr',
      Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr',
      show ((List.range ℓ).map (fun s => p.contains ((s + ℓ - r) % ℓ))).zip
            ((List.range ℓ).map (fun s => q.contains ((s + ℓ - r') % ℓ)))
        = (List.range ℓ).map (fun s => (p.contains ((s + ℓ - r) % ℓ), q.contains ((s + ℓ - r') % ℓ)))
        from by rw [List.zip_map'],
      List.countP_map, ← List.countP_eq_length_filter]
  rfl

/-! ## §10. ★★★★★★ THE OVERLAP SPLITS BLOCKWISE — the step §9 was reaching for.

`css_condition` is `∀ hxrow hzrow, dotBit hxrow hzrow = false`, and `dotBit` is the PARITY of the
overlap count.  So the whole condition follows from one arithmetic fact:

> the overlap of two lifted rows is EVEN.

§10 supplies the decomposition that makes that fact provable at any code size.  A lifted row is the
concatenation of one `ℓ`-wide circulant row per ring column, so the overlap of two lifted rows is the
SUM of the per-ring-column overlaps — `overlap_liftRow` below.  Nothing here computes on a matrix:
the statements are ∀-`ℓ`, ∀-seed, and they hold at `n = 5278` exactly as at `n = 15`.

⚠ **WHY THIS IS THE RIGHT DECOMPOSITION, AND NOT MERELY A CONVENIENT ONE.**  For the lifted product
the two halves of `Hx = [A ⊗ I | I ⊗ A†]` and `Hz = [I ⊗ A | A† ⊗ I]` contribute the ring elements
`A[a][s]·(A[t][u])†` and `(A[t][u])†·A[a][s]` respectively — the SAME element, because `circMul` is
commutative (`circMul_comm`, §4).  Two equal contributions sum to zero in characteristic 2.  So the
cancellation is `2x = 0` and needs no convolution-coefficient machinery at all; it needs exactly the
blockwise split proved here, plus the index bookkeeping that identifies the two blocks. -/

/-- An even overlap is an orthogonal pair.  `dotBit` is `decide (overlap % 2 = 1)`, so this is the
whole bridge from counting to the CSS predicate. -/
theorem dotBit_eq_false_of_even (a b : BoolVec)
    (h : ((a.zip b).countP (fun p => p.1 && p.2)) % 2 = 0) : dotBit a b = false := by
  unfold dotBit; rw [h]; rfl

/-- **★★★★★ ZIPPING TWO BLOCK-CONCATENATIONS SPLITS BLOCKWISE.**  When every block on both sides has
the same width `ℓ`, the overlap of the concatenations is the sum of the per-block overlaps.

⚠ The uniform-width hypotheses are load-bearing: with ragged blocks `zip` would straddle a block
boundary and the sum would count the wrong pairs.  Circulant rows are all `ℓ` wide
(`circulant_row_length`), which is why the lifted product satisfies this. -/
theorem countP_zip_flatMap_uniform {α : Type} (f g : α → List Bool) (ℓ : Nat)
    (hf : ∀ x, (f x).length = ℓ) (hg : ∀ x, (g x).length = ℓ) :
    ∀ (xs ys : List α), xs.length = ys.length →
      (((xs.flatMap f).zip (ys.flatMap g)).countP (fun p => p.1 && p.2))
        = ((xs.zip ys).map
            (fun q => ((f q.1).zip (g q.2)).countP (fun p => p.1 && p.2))).sum := by
  intro xs
  induction xs with
  | nil => intro ys _; simp
  | cons x xs ih =>
      intro ys hlen
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := by simpa using hlen
          simp only [List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
          rw [List.zip_append (by rw [hf x, hg y]), List.countP_append, ih ys hlen']

/-- A lifted row is the concatenation of its per-ring-column circulant rows. -/
theorem liftRow_flatMap (ℓ : Nat) (prow : List Circ) (r : Nat) :
    (prow.map (fun e => circulant ℓ e)).flatMap (fun blk => blk.getD r [])
      = prow.flatMap (fun e => (circulant ℓ e).getD r []) := by
  induction prow with
  | nil => rfl
  | cons e t ih => simp only [List.map_cons, List.flatMap_cons, ih]

/-- **★★★★★★ THE OVERLAP OF TWO LIFTED ROWS IS THE SUM OF THE PER-RING-COLUMN OVERLAPS.**

This is the statement §9 was reaching for, and it is the one that scales: it never mentions `n`,
never builds a matrix, and holds for every `ℓ` and every seed.  With it, `css_condition` reduces to
showing that sum is even — which for `LP(A, A†)` is the `2x = 0` cancellation described above. -/
theorem overlap_liftRow (ℓ : Nat) (prow qrow : List Circ) (r r' : Nat)
    (hr : r < ℓ) (hr' : r' < ℓ) (hlen : prow.length = qrow.length) :
    (((prow.map (fun e => circulant ℓ e)).flatMap (fun blk => blk.getD r [])).zip
      ((qrow.map (fun e => circulant ℓ e)).flatMap (fun blk => blk.getD r'
        []))).countP (fun p => p.1 && p.2)
      = ((prow.zip qrow).map (fun q =>
          (((circulant ℓ q.1).getD r []).zip ((circulant ℓ q.2).getD r'
            [])).countP (fun p => p.1 && p.2))).sum := by
  rw [liftRow_flatMap ℓ prow r, liftRow_flatMap ℓ qrow r']
  exact countP_zip_flatMap_uniform _ _ ℓ
    (fun e => circulant_row_length ℓ e r hr) (fun e => circulant_row_length ℓ e r' hr')
    prow qrow hlen

/-- **★★★★ THE REMAINING OBLIGATION, NAMED.**  Everything above is unconditional; what closes
`liftedProduct_css_condition` is exactly this and nothing else: for the lifted product's own row
pair, that per-ring-column sum is even.

⚠ Stated as a definition rather than proved, so the gap is a NAMED OBJECT with a type, not a
sentence in a header.  §10's decomposition is what makes it a statement about the SEED (`rA · nA`
ring columns) instead of about `n` columns of GF(2) — the difference between an obligation that can
be discharged by algebra and one that cannot be discharged at all. -/
def LPOverlapEven (ℓ : Nat) (A : List (List Circ)) (rA nA : Nat) : Prop :=
  ∀ i j r r', r < ℓ → r' < ℓ →
    ((((pHcat (pKron ℓ A (pIdent nA)) (pKron ℓ (pIdent rA) (pDagger ℓ A))).getD i []).zip
       ((pHcat (pKron ℓ (pIdent nA) A) (pKron ℓ (pDagger ℓ A) (pIdent rA))).getD j [])).map
      (fun q => (((circulant ℓ q.1).getD r []).zip
        ((circulant ℓ q.2).getD r' [])).countP (fun p => p.1 && p.2))).sum % 2 = 0

/-! ## §11. ★★★★★★ STABILIZER WEIGHT — A CONCRETE PROPERTY OF THE REAL CODES, AT FULL SIZE.

The paper's Extended Data Table `tab:all_codes` gives a "Weight" column: 8 for the processor seed,
10 for all three memory seeds.  It is not decoration — the paper says the stabilizer weight "is
related to how many entangling gates are needed for stabilizer measurements", and Appendix
`app:surgery` costs the operation zone by the physical weight of the operators being measured.  So
it is the number a gadget's cost is charged against.

Proving it at `n = 5278` by `decide` is out of reach and `native_decide` is forbidden.  §10's
decomposition removes the need for either: a lifted row is a concatenation of circulant rows, so its
GF(2) weight is the SUM of the per-ring-column weights, and each of those is `1` for a monomial and
`0` for zero.  The whole statement therefore reduces to **counting the non-zero entries of one ring
row** — and the ring matrix of a `3×7` seed is `21 × 58` **whatever `ℓ` is**.

⚠ THAT ℓ-INDEPENDENCE IS THE ENTIRE POINT.  `lp16`, `lp20` and `lp24` differ only in `ℓ`
(45 / 75 / 91), so they share one ring matrix shape and one weight proof; the 2610, 4350 and 5278
GF(2) columns never appear.  Measured on the real seeds: every ring row of `pHx` and `pHz` has
exactly `rA + nA` non-zero entries, and every entry is a monomial or zero. -/

/-- The `r`-th row of a MONOMIAL circulant has exactly one set bit — at column `(k + r) mod ℓ`. -/
theorem circulant_row_weight_monomial (ℓ k r : Nat) (hk : k < ℓ) (hr : r < ℓ) :
    (((circulant ℓ [k]).getD r []).countP id) = 1 := by
  have hℓ : 0 < ℓ := by omega
  have hc : (k + r) % ℓ < ℓ := Nat.mod_lt _ hℓ
  have hmod : (k + r) % ℓ = if k + r < ℓ then k + r else k + r - ℓ := by
    by_cases h : k + r < ℓ
    · rw [if_pos h, Nat.mod_eq_of_lt h]
    · rw [if_neg h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [circulant_getD_row ℓ [k] r hr, Nat.mod_eq_of_lt hr, List.countP_map]
  have hpred : ∀ s ∈ List.range ℓ,
      (id ∘ fun s => List.contains [k] ((s + ℓ - r) % ℓ)) s = decide (s = (k + r) % ℓ) := by
    intro s hs
    have hsl : s < ℓ := List.mem_range.mp hs
    simp only [Function.comp_def, id_eq, List.contains_cons, List.contains_nil, Bool.or_false]
    rw [subMod s r ℓ hr hsl, hmod]
    -- ⚠ `==` against `decide` is a Bool equation; `omega` needs the Prop iff.
    split_ifs <;>
      (rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; omega)
  rw [List.countP_congr (fun s hs => by rw [hpred s hs])]
  -- `range m` lists each value once, so the equality test fires exactly once below `m`.
  have key : ∀ (m c : Nat), c < m → (List.range m).countP (fun s => decide (s = c)) = 1 := by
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
            simp only [decide_eq_true_eq]
            omega
          rw [hz]; simp
        · have hcp : c < p := by omega
          rw [ih c hcp]
          have hne : ¬ (p = c) := fun e => h e.symm
          simp [hne]
  exact key ℓ ((k + r) % ℓ) hc

/-- The `r`-th row of the ZERO circulant has no set bits. -/
theorem circulant_row_weight_nil (ℓ r : Nat) (hr : r < ℓ) :
    (((circulant ℓ []).getD r []).countP id) = 0 := by
  rw [circulant_getD_row ℓ [] r hr, List.countP_map]
  simp [Function.comp_def]

/-- **★★★★★ A LIFTED ROW'S WEIGHT IS THE SUM OF ITS PER-RING-COLUMN WEIGHTS.**  This is `overlap_
liftRow`'s one-sided companion, and it is what takes the weight statement off `n` GF(2) columns. -/
theorem liftRow_weight (ℓ : Nat) (prow : List Circ) (r : Nat) :
    (((prow.map (fun e => circulant ℓ e)).flatMap (fun blk => blk.getD r [])).countP id)
      = (prow.map (fun e => ((circulant ℓ e).getD r []).countP id)).sum := by
  rw [liftRow_flatMap ℓ prow r, List.countP_flatMap]
  simp [Function.comp_def]

/-- Every entry of a ring row is a monomial (`[k]`, `k < ℓ`) or zero. -/
def MonomialRow (ℓ : Nat) (prow : List Circ) : Prop :=
  ∀ e ∈ prow, e = [] ∨ ∃ k, k < ℓ ∧ e = [k]

/-- **★★★★★★ THE WEIGHT OF A LIFTED ROW IS ITS RING ROW'S NON-ZERO COUNT.**

∀-`ℓ`, ∀-seed, no computation on `n`.  Applied to `lp24` this says: every stabilizer of a
`[[5278, 1480]]` code has weight exactly the number of non-zero entries in a 58-entry ring row. -/
theorem liftRow_weight_eq_nonzero_count (ℓ : Nat) (prow : List Circ) (r : Nat) (hr : r < ℓ)
    (hm : MonomialRow ℓ prow) :
    (((prow.map (fun e => circulant ℓ e)).flatMap (fun blk => blk.getD r [])).countP id)
      = prow.countP (fun e => !e.isEmpty) := by
  rw [liftRow_weight ℓ prow r]
  induction prow with
  | nil => rfl
  | cons e t ih =>
      have hmt : MonomialRow ℓ t := fun x hx => hm x (List.mem_cons_of_mem _ hx)
      rcases hm e List.mem_cons_self with rfl | ⟨k, hk, rfl⟩
      · simp only [List.map_cons, List.sum_cons, List.countP_cons, ih hmt,
                   circulant_row_weight_nil ℓ r hr]
        simp
      · simp only [List.map_cons, List.sum_cons, List.countP_cons, ih hmt,
                   circulant_row_weight_monomial ℓ k r hk hr, List.isEmpty_cons,
                   Bool.not_false, if_true]
        omega

/-- Rows of a lifted matrix are exactly the lifted `(ring row, sub-row)` pairs. -/
theorem mem_liftMat (ℓ : Nat) (A : List (List Circ)) (row : List Bool) :
    row ∈ liftMat ℓ A ↔ ∃ prow ∈ A, ∃ r, r < ℓ ∧
      row = (prow.map (fun e => circulant ℓ e)).flatMap (fun blk => blk.getD r []) := by
  unfold liftMat
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨prow, hp, r, hr, rfl⟩; exact ⟨prow, hp, r, hr, rfl⟩
  · rintro ⟨prow, hp, r, hr, rfl⟩; exact ⟨prow, hp, r, hr, rfl⟩

/-- Decidable form of `MonomialRow`, so a concrete seed can discharge it by `decide` at RING size. -/
def monomialRowB (ℓ : Nat) (prow : List Circ) : Bool :=
  prow.all (fun e => e.isEmpty || (e.length == 1 && e.all (fun k => decide (k < ℓ))))

theorem monomialRow_of_B (ℓ : Nat) (prow : List Circ) (h : monomialRowB ℓ prow = true) :
    MonomialRow ℓ prow := by
  intro e he
  have := (List.all_eq_true.mp h) e he
  rcases e with _ | ⟨k, t⟩
  · exact Or.inl rfl
  · right
    simp only [List.isEmpty_cons, Bool.false_or, Bool.and_eq_true,
               List.length_cons, beq_iff_eq, List.all_cons, decide_eq_true_eq] at this
    obtain ⟨hlen, hk, _⟩ := this
    rcases t with _ | ⟨k', t'⟩
    · exact ⟨k, hk, rfl⟩
    · simp at hlen

/-- **★★★★★★ EVERY STABILIZER OF A LIFTED-PRODUCT CODE HAS THE RING ROW'S NON-ZERO COUNT.**

∀-`ℓ`, ∀-seed.  The two hypotheses are RING-level and of fixed size — `21 × 58` for a `3×7` seed,
whatever `ℓ` is — so a concrete code discharges them by `decide` on the seed while the conclusion
speaks about all `(rA·nA)·ℓ` stabilizers over `n` columns. -/
theorem liftMat_row_weight_uniform (ℓ w : Nat) (A : List (List Circ))
    (hm : ∀ prow ∈ A, MonomialRow ℓ prow)
    (hw : ∀ prow ∈ A, prow.countP (fun e => !e.isEmpty) = w) :
    ∀ row ∈ liftMat ℓ A, row.countP id = w := by
  intro row hrow
  obtain ⟨prow, hp, r, hr, rfl⟩ := (mem_liftMat ℓ A row).1 hrow
  rw [liftRow_weight_eq_nonzero_count ℓ prow r hr (hm prow hp)]
  exact hw prow hp

/-- The ring-level side condition, as ONE decidable Bool on the seed. -/
def ringRowsUniform (ℓ w : Nat) (A : List (List Circ)) : Bool :=
  A.all (fun prow => monomialRowB ℓ prow && decide (prow.countP (fun e => !e.isEmpty) = w))

/-- **★★★★★ THE FORM A CONCRETE CODE USES.**  One `decide` at ring size discharges the weight of
every stabilizer of the lifted code. -/
theorem liftMat_row_weight_of_ringRowsUniform (ℓ w : Nat) (A : List (List Circ))
    (h : ringRowsUniform ℓ w A = true) : ∀ row ∈ liftMat ℓ A, row.countP id = w := by
  refine liftMat_row_weight_uniform ℓ w A (fun prow hp => ?_) (fun prow hp => ?_)
  · exact monomialRow_of_B ℓ prow ((Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) prow hp)).1
  · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) prow hp)).2

/-! ## §12. THE GATE.

⚠ THIS FILE WAS UNGATED.  Every theorem in it — including `liftedProduct_well_shaped`, which is
what gives `lp16`/`lp20`/`lp24`/`lpproc` their well-shapedness at 2610–5278 columns without a
`decide` — carried no `#verify_clean`.  The header's "no `sorry`, no `axiom`, no `native_decide`"
was a comment, not a check. -/

#verify_clean subMod
#verify_clean negMod
#verify_clean dagger_contains
#verify_clean circulant_circDagger_eq_transpose
#verify_clean circMul_comm
#verify_clean circulant_row_length
#verify_clean liftRow_length
#verify_clean liftMat_row_length
#verify_clean getElem?_flatMap_uniform
#verify_clean liftMat_entry
#verify_clean pKron_row_length
#verify_clean pHcat_row_length
#verify_clean pIdent_row_length
#verify_clean pDagger_row_length
#verify_clean matrix_has_n_cols_of
#verify_clean liftedProduct_well_shaped
#verify_clean circulant_getD_row
#verify_clean circulant_rows_zip
#verify_clean dotBit_eq_false_of_even
#verify_clean countP_zip_flatMap_uniform
#verify_clean liftRow_flatMap
#verify_clean overlap_liftRow
#verify_clean circulant_row_weight_monomial
#verify_clean circulant_row_weight_nil
#verify_clean liftRow_weight
#verify_clean liftRow_weight_eq_nonzero_count
#verify_clean mem_liftMat
#verify_clean monomialRow_of_B
#verify_clean liftMat_row_weight_uniform
#verify_clean liftMat_row_weight_of_ringRowsUniform

end FormalRV.QEC.Algebraic
