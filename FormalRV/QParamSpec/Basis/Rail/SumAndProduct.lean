import FormalRV.QParamSpec.Basis.Rail.NatValues

/-!
# The `Σ` and `Π` arms and the binary-weight identities

The value lemmas of `SExpr.sum` and `SExpr.prod` (`valN_sum`, `valN_prod`), Draper's binary-weight
identity inside `SExpr.evalF` (`binWeight`, `sum_shr_eq_sub_binWeight`, `valN_sum_shr_succ`), the
popcount forms and the three carry-tree sums (`popCount_eq_binWeight`, `draperPSum`, `draperGSum`,
`draperCSum`), and the array-`Σ` bridge for a cell that reads a table (`valN_sum_bit_idx`), with its
sanity checks and negative controls.
-/

namespace FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ### §8b the Σ arm

**THE `.sum` ARM FOLDS OVER A `List ℂ`, NOT A `List Nat` — AND THE `.prog` GRAMMAR NEVER SAYS
SO.**  `QParamExpr.lean:409` reads

```
| f, c, .sum v bd bo => (List.range n).foldl (fun acc k => acc + evalF de f (c.withVar v (k : ℂ)) bo) 0
```

and the `(k : ℂ)` is a type ASCRIPTION, so the elaborator assigns the fold's element type `ℂ` and
COERCES `List.range n` to `List ℂ` — the binder `k` is a complex number, and the list arrives as
`do let a ← List.range n; pure ↑a`.  A Σ lemma stated over `List Nat` therefore does not match, and
neither does one stated over `.map`: the bridge is `simp [List.map_eq_flatMap]`.  Paid for once;
this is why §8 had no Σ arm.

Needed by every Σ-`define` in the corpus — `Grover`'s `andChainOut`, `Shor`'s `majWord` /
`popc` / `nzCnt`, `primer`'s `popCountBelow`. -/

/-- the ℂ fold of a ℕ-valued body IS the ℕ fold, cast — the induction the Σ arm needs.
    BOUNDED: `hg` is required only ON THE LIST.  See `valN_sum`. -/
theorem foldl_add_castC (bo : ℂ → ℂ) (g : Nat → Nat) :
    ∀ (L : List Nat), (∀ k ∈ L, bo ((k : Nat) : ℂ) = ((g k : Nat) : ℂ)) → ∀ (a : Nat),
      (L.map (fun x : Nat => ((x : Nat) : ℂ))).foldl (fun acc k => acc + bo k) ((a : Nat) : ℂ)
        = ((L.foldl (fun acc k => acc + g k) a : Nat) : ℂ) := by
  intro L
  induction L with
  | nil => intro _ a; rfl
  | cons k ks ih =>
      intro hg a
      show (ks.map _).foldl _ (((a : Nat) : ℂ) + bo ((k : Nat) : ℂ)) = _
      rw [hg k (by simp), ← Nat.cast_add]
      exact ih (fun j hj => hg j (List.mem_cons_of_mem _ hj)) (a + g k)

/-- **THE Σ ARM.**  A `Σ v < bd . bo` whose body means a natural number means the ℕ fold.

**`hbo` IS BOUNDED BY `k < n`, AND THE FIRST REAL CONSUMER PROVED WHY.**  As first shipped this
asked for `∀ k`, exactly the over-strength §5's loop rule had.  `Shor.prog`'s `majWord` is
`Σ i < n . (carryAt(i,…) ⊕ bit(u,i)) * 2^i`, and `carryAt i` needs fuel `2*i+1`: at the body's fuel
the equation holds for `i < n` and is FALSE beyond it.  An unbounded `hbo` is unmeetable by any
fuel-bounded body — i.e. by every recursive `define` in the corpus. -/
theorem valN_sum (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat)
    (hbd : SExpr.evalF de fuel c bd = (n : ℂ))
    (hbo : ∀ k : Nat, k < n →
      SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) bo = ((g k : Nat) : ℂ)) :
    SExpr.evalF de fuel c (SExpr.sum v bd bo)
      = (((List.range n).foldl (fun acc k => acc + g k) 0 : Nat) : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.sum v bd bo)
      = ((List.range (toN (SExpr.evalF de fuel c bd))).map (fun x : Nat => ((x : Nat) : ℂ))).foldl
          (fun acc (k : ℂ) => acc + SExpr.evalF de fuel (c.withVar v k) bo) 0 := by
    conv_lhs => rw [SExpr.evalF]
    simp [List.map_eq_flatMap]
  rw [hstep, valN_toN hbd]
  have h := foldl_add_castC (fun z => SExpr.evalF de fuel (c.withVar v z) bo) g
    (List.range n) (fun k hk => hbo k (List.mem_range.mp hk)) 0
  simpa using! h

/-- ANTI-VACUITY for §8b: it COMPUTES — `Σ i < 3 . i` is `3`. -/
theorem valN_sum_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) :
    SExpr.evalF de fuel c (SExpr.sum "i" (SExpr.lit 3) (SExpr.var "i")) = ((3 : Nat) : ℂ) := by
  rw [valN_sum de fuel c "i" (SExpr.lit 3) (SExpr.var "i") 3 (fun k => k)
        (evalF_lit_any _ _ _ _)
        (fun k _ => valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))]
  congr 1

/-! ### §8b′ The Π arm — the twin `SExpr.prod` never had

**`SExpr.prod` HAS EXISTED SINCE THE GRAMMAR WAS WRITTEN AND HAD NO VALUE LEMMA.**
`SExpr` (`FormalRV/QParamSpec/QParam/QParamExpr.lean`) declares it, `SExpr.evalF` folds it — and §8b shipped `valN_sum` alone,
so every `Π`-`define` in the corpus was unreadable.  There are two, one per paper, and they are the
SAME formula: `GE2021.prog:ppSpec` and `Gidney2025.prog`'s power-product spec

    define ppSpec(k, a, S) = Π j < k . (1 - bit(S, j) + bit(S, j)*bit(a, j))

⇒ `powerProduct`'s `ensures` evaluated to whatever the missing arm left it as, and no row could
touch it.  Same defect class as `andN` having no chain (§8a″), one constructor over.

The proof is `valN_sum`'s with `+ ↦ *` and `0 ↦ 1`; the two folds differ only in their monoid,
which is why this is a copy of the STRUCTURE and not of an argument.

`hbo` IS BOUNDED BY `k < n` for the reason §8b records at length: an unbounded `hbo` is unmeetable
by any fuel-bounded body, i.e. by every recursive `define` in the corpus. -/

/-- the ℂ product-fold of a ℕ-valued body IS the ℕ fold, cast. -/
theorem foldl_mul_castC (bo : ℂ → ℂ) (g : Nat → Nat) :
    ∀ (L : List Nat), (∀ k ∈ L, bo ((k : Nat) : ℂ) = ((g k : Nat) : ℂ)) → ∀ (a : Nat),
      (L.map (fun x : Nat => ((x : Nat) : ℂ))).foldl (fun acc k => acc * bo k) ((a : Nat) : ℂ)
        = ((L.foldl (fun acc k => acc * g k) a : Nat) : ℂ) := by
  intro L
  induction L with
  | nil => intro _ a; rfl
  | cons k ks ih =>
      intro hg a
      show (ks.map _).foldl _ (((a : Nat) : ℂ) * bo ((k : Nat) : ℂ)) = _
      rw [hg k (by simp), ← Nat.cast_mul]
      exact ih (fun j hj => hg j (List.mem_cons_of_mem _ hj)) (a * g k)

/-- **THE Π ARM.**  A `Π v < bd . bo` whose body means a natural number means the ℕ fold. -/
theorem valN_prod (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat)
    (hbd : SExpr.evalF de fuel c bd = (n : ℂ))
    (hbo : ∀ k : Nat, k < n →
      SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) bo = ((g k : Nat) : ℂ)) :
    SExpr.evalF de fuel c (SExpr.prod v bd bo)
      = (((List.range n).foldl (fun acc k => acc * g k) 1 : Nat) : ℂ) := by
  have hstep : SExpr.evalF de fuel c (SExpr.prod v bd bo)
      = ((List.range (toN (SExpr.evalF de fuel c bd))).map (fun x : Nat => ((x : Nat) : ℂ))).foldl
          (fun acc (k : ℂ) => acc * SExpr.evalF de fuel (c.withVar v k) bo) 1 := by
    conv_lhs => rw [SExpr.evalF]
    simp [List.map_eq_flatMap]
  rw [hstep, valN_toN hbd]
  have h := foldl_mul_castC (fun z => SExpr.evalF de fuel (c.withVar v z) bo) g
    (List.range n) (fun k hk => hbo k (List.mem_range.mp hk)) 1
  simpa using! h

/-- ANTI-VACUITY for §8b′: it COMPUTES, and at a body that is not constant — `Π j < 3 . (j+1)`
    is `6`.  A witness at `Π j < n . 1` would pass with the fold's monoid wrong. -/
theorem valN_prod_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) :
    SExpr.evalF de fuel c
        (SExpr.prod "i" (SExpr.lit 3) (SExpr.add (SExpr.var "i") (SExpr.lit 1)))
      = ((6 : Nat) : ℂ) := by
  rw [valN_prod de fuel c "i" (SExpr.lit 3) (SExpr.add (SExpr.var "i") (SExpr.lit 1)) 3
        (fun k => k + 1) (evalF_lit_any _ _ _ _)
        (fun k _ => evalF_add_nat _ _ _ _ _ k 1
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])) (evalF_lit_any _ _ _ _))]
  congr 1

/-- **A `(-1)^…` SIGN, EVALUATED.**  `valN_pow` cannot do this: its base has to be a
    NATURAL, and a sign's base is not.  `SExpr.pow` is a `zpow`, so the whole content is that a
    natural-valued exponent makes it an ordinary `pow` — which is what every sign row then reasons
    about with `pow_add` / `Even`.

    Stated for `(-1)` alone rather than for a general base, because that is the only non-natural
    base the corpus's `ensures` scalars use, and a general statement would have to carry a
    `≠ 0` side condition no row can discharge from a parse. -/
theorem valN_pow_neg_one (de : DefEnv) (fuel : Nat) (c : Ctx) (e : SExpr) (n : Nat)
    (he : SExpr.evalF de fuel c e = (n : ℂ)) :
    SExpr.evalF de fuel c ((SExpr.neg (SExpr.lit 1)).pow e) = (-1 : ℂ) ^ n := by
  simp only [SExpr.evalF, he, toI_natCast]
  rw [zpow_natCast]
  norm_num

/-- ANTI-VACUITY, AND AT AN **ODD** EXPONENT.  A sign lemma checked only at an even exponent
    would be satisfied by the constant `1`; `Σ i < 3 . i` is `3`, and `(-1)³ = -1`. -/
theorem valN_pow_neg_one_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) :
    SExpr.evalF de fuel c
        ((SExpr.neg (SExpr.lit 1)).pow (SExpr.sum "i" (SExpr.lit 3) (SExpr.var "i")))
      = (-1 : ℂ) := by
  rw [valN_pow_neg_one de fuel c _ 3
    (valN_sum de fuel c "i" (SExpr.lit 3) (SExpr.var "i") 3 (fun k => k)
      (evalF_lit_any _ _ _ _)
      (fun k _ => valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])))]
  norm_num

/-- **THE `List.foldl` `valN_sum` HANDS BACK IS A `Finset.range` SUM.**

Needed because the two halves of the resource rail speak different dialects: `SExpr.evalF`'s
`.sum` arm is a `List.range` fold (`SExpr.evalF` in `FormalRV/QParamSpec/QParam/QParamExpr.lean`) while `Grover.cost_unrollAsc_sum` and
`Meaning.ResourceSumOver` state their answers as `∑ k ∈ Finset.range m`.  Without this bridge a
Σ-valued `resource` line cannot be compared with a varying-cell loop's cost at all. -/
theorem foldl_range_add_eq_sum (g : Nat → Nat) : ∀ m : Nat,
    (List.range m).foldl (fun acc k => acc + g k) 0 = ∑ k ∈ Finset.range m, g k := by
  intro m
  induction m with
  | zero => simp
  | succ p ih =>
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
      rfl

/-! ### §8b′ Draper's binary-weight identity, inside `SExpr.evalF`

**`Σ_{i≥1} ⌊n/2ⁱ⌋ = n − w(n)`** — `log-adder.tex:137-138`, eq. `wn-eqn`.  A per-paper agent
proving Cain–Xu's QCLA columns named this as one of exactly two blockers: our circuits produce the
Σ (one carry-tree round per `i`), Draper's closed forms are stated in `w(n)` and `⌊log n⌋`, and
without the bridge NO Draper column can ever close.

**THE ARITHMETIC IS MATHLIB'S, AND IT WAS CHECKED BEFORE ANY INDUCTION WAS WRITTEN.**
`Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits` (`Mathlib/Data/Nat/Digits/Lemmas.lean:199`)
reads `(p − 1) * ∑ i ∈ range (log p n).succ, n / p ^ i.succ = n − (p.digits n).sum`; at `p = 2` the
left factor is `1` and the digit sum IS the popcount.  Nothing about ℕ is re-proved below.  What
IS built is the two things Mathlib cannot supply:

1. **the stationary-bound generalisation** — the paper's Σ runs to `⌊log n⌋`, but a `.prog` loop
   runs to whatever bound its own `for` says, so the identity is needed at ANY `b` with `n < 2ᵇ`;
2. **the transport into `evalF`** — the hard half.  `SExpr.evalF` lands in ℂ and `toN` is
   `noncomputable` (`toN` in `FormalRV/QParamSpec/QParam/QParamExpr.lean`), so this can never be `#eval`'d; it is discharged
   SYMBOLICALLY through §8b's Σ arm, §8's `valN_shr`/`evalF_add_nat`/`valN_var`, and nothing else.

**`w` IS NOT IN THE GRAMMAR AND CANNOT BE ADDED** (`never-add-spec-syntax-and-fix-defective-specs`).
`SExpr` has `sum`, `shr` and `ilog2` and no popcount, so a `.prog` `resource` line CANNOT be
written as `n - w(n)`: it must be written as the Σ.  ⇒ the deliverable is the CLOSED FORM OF THE Σ
ARM, and `binWeight` below exists to NAME that closed form on the Lean side so a Draper column can
be compared with the paper — it is not, and must not become, a spec-language leaf. -/

/-- `w(n)` — the binary weight (popcount), as the base-2 digit sum.  LEAN-SIDE ONLY; see §8b′'s
    header for why this is deliberately not an `SExpr` leaf. -/
def binWeight (n : Nat) : Nat := (Nat.digits 2 n).sum

/-- `w(n) ≤ n`, so `n − w(n)` is honest under ℕ monus. -/
theorem binWeight_le (n : Nat) : binWeight n ≤ n := Nat.digit_sum_le 2 n

/-- **THE IDENTITY, AT ANY BOUND PAST WHICH THE TERMS VANISH.**

`∑_{i<b} ⌊n/2^(i+1)⌋ = n − w(n)` whenever `n < 2ᵇ`.  The bound is the loop's own trip count, not
`⌊log n⌋`: a carry tree over an `n`-bit register runs a fixed number of rounds and the identity has
to hold at THAT number.  Terms past `⌊log₂ n⌋` are `0`, which is the whole content added to
Mathlib's `log`-bounded form. -/
theorem sum_shr_eq_sub_binWeight (n b : Nat) (hb : n < 2 ^ b) :
    ∑ i ∈ Finset.range b, n / 2 ^ (i + 1) = n - binWeight n := by
  have key : ∑ i ∈ Finset.range (Nat.log 2 n + 1), n / 2 ^ (i + 1) = n - binWeight n := by
    have h := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := 2) n
    simpa [binWeight] using! h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [binWeight]
  · have hlog : Nat.log 2 n + 1 ≤ b := Nat.log_lt_of_lt_pow hn.ne' hb
    rw [← key]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hlog) ?_).symm
    intro i _ hni
    simp only [Finset.mem_range, not_lt] at hni
    exact Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- **THE Σ OF SHIFTS, IN CLOSED FORM, INSIDE `SExpr.evalF`** — the bridge itself.

A parsed line `Σ i < B . (N >> (i + 1))` — the ONLY way the grammar can express Draper's Σ — reads
as the natural number `n − w(n)`, provided the bound admits `n < 2^b`.

`hnE` is quantified over the binder value because `N` is read INSIDE the Σ's context; at the
overwhelmingly common `N = .var "n"` it is discharged by one `simp [Ctx.withVar, Ctx.lookupVar]`,
since `withVar` shadows `v` and not `n`. -/
theorem valN_sum_shr_succ (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String)
    (bd nE : SExpr) (n b : Nat)
    (hbd : SExpr.evalF de fuel c bd = (b : ℂ))
    (hnE : ∀ k : Nat, SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) nE = (n : ℂ))
    (hb : n < 2 ^ b) :
    SExpr.evalF de fuel c (SExpr.sum v bd (SExpr.shr nE (SExpr.add (.var v) (.lit 1))))
      = ((n - binWeight n : Nat) : ℂ) := by
  rw [valN_sum de fuel c v bd (SExpr.shr nE (SExpr.add (.var v) (.lit 1))) b
        (fun k => n / 2 ^ (k + 1)) hbd
        (fun k _ => valN_shr de fuel _ _ _ n (k + 1) (hnE k)
          (evalF_add_nat de fuel _ _ _ k 1
            (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
            (evalF_lit_any _ _ _ _))),
      foldl_range_add_eq_sum, sum_shr_eq_sub_binWeight n b hb]

/-- …AND AT THE `toI` BOUNDARY, which is where `specCostOK` and `ResourceSumOver` read. -/
theorem toI_sum_shr_succ (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String)
    (bd nE : SExpr) (n b : Nat)
    (hbd : SExpr.evalF de fuel c bd = (b : ℂ))
    (hnE : ∀ k : Nat, SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) nE = (n : ℂ))
    (hb : n < 2 ^ b) :
    toI (SExpr.evalF de fuel c (SExpr.sum v bd (SExpr.shr nE (SExpr.add (.var v) (.lit 1)))))
      = ((n - binWeight n : Nat) : ℤ) := by
  rw [valN_sum_shr_succ de fuel c v bd nE n b hbd hnE hb, toI_natCast]

/-- **§8b MEETS THE LOOP RULE: A Σ LINE *IS* THE SUM OF ITS CELL LINES.**

This is the equation `Meaning.ResourceSumOver` demands, and it is the ONLY thing standing
between a Σ-valued `resource` line and a `SpecCost.unrollAscSum` column.  Without it every lane
with a varying loop re-derives the Σ arm; with it, a lane supplies `hbo` (what one trip's line
reads to) and nothing else.

BODY-AGNOSTIC.  `bo` is arbitrary — the Draper carry tree's `N >> (v+1)` is one instance, and the
closed form of THAT instance is `toI_sum_shr_succ`.  `hbo` is bounded by `k < b` for the reason
`valN_sum`'s docstring gives: an unbounded cell equation is unmeetable by a fuel-bounded body. -/
theorem toI_sum_eq_sum_toI_body (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String)
    (bd bo : SExpr) (b : Nat) (g : Nat → Nat)
    (hbd : SExpr.evalF de fuel c bd = (b : ℂ))
    (hbo : ∀ k : Nat, k < b →
      SExpr.evalF de fuel (c.withVar v ((k : Nat) : ℂ)) bo = ((g k : Nat) : ℂ)) :
    toI (SExpr.evalF de fuel c (SExpr.sum v bd bo))
      = ∑ i ∈ Finset.range b, toI (SExpr.evalF de fuel (c.withVar v ((i : Nat) : ℂ)) bo) := by
  rw [valN_sum de fuel c v bd bo b g hbd hbo, foldl_range_add_eq_sum, toI_natCast, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i hi => by rw [hbo i (Finset.mem_range.mp hi), toI_natCast])

/-- **…AND THE SIDE CONDITION ITSELF, DISCHARGED.**  `hmem` is the lane's only input: the
    composite's line for key `k` is the Σ, and the cell's line for that key is the Σ's body.  Every
    other ingredient is §8b's.  The per-trip contexts are `c.withVar v i` — which is exactly what
    `elab_forRange` binds on the circuit side, so the two halves of the loop rule agree by
    construction rather than by a lane's choice of `cc`. -/
theorem resourceSumOver_of_sum_line (de : DefEnv) (c : Ctx) (v : String)
    {B1 B : SpecBlock} (bd bo : SExpr) (b : Nat) (g : Nat → Nat)
    (hbd : SExpr.evalF de 64 c bd = (b : ℂ))
    (hbo : ∀ k : Nat, k < b →
      SExpr.evalF de 64 (c.withVar v ((k : Nat) : ℂ)) bo = ((g k : Nat) : ℂ))
    (hmem : ∀ (k : ResKey) (e : SExpr), (k, e) ∈ B.resource →
      e = SExpr.sum v bd bo ∧ (k, bo) ∈ B1.resource) :
    Meaning.ResourceSumOver de 64 (fun i => c.withVar v ((i : Nat) : ℂ)) c b B1 B := by
  intro k e hm
  obtain ⟨rfl, hb1⟩ := hmem k e hm
  exact ⟨bo, hb1, toI_sum_eq_sum_toI_body de 64 c v bd bo b g hbd hbo⟩

/-- **ANTI-VACUITY AND CROSS-CHECK FOR §8b′, ON A NUMBER WHOSE THREE TERMS DIFFER.**

At `n = 11 = 1011₂`: `w(11) = 3` and `⌊11/2⌋ + ⌊11/4⌋ + ⌊11/8⌋ + ⌊11/16⌋ = 5 + 2 + 1 + 0 = 8
= 11 − 3`.  The point of `11` rather than a power of two is that every term is DIFFERENT and the
closed form is not reachable by a degenerate reading. -/
theorem sum_shr_eq_sub_binWeight_at_eleven :
    ∑ i ∈ Finset.range 4, 11 / 2 ^ (i + 1) = 8 ∧ binWeight 11 = 3 ∧ (11 : Nat) - binWeight 11 = 8 :=
  ⟨by decide, by decide, by decide⟩

/-- …and the EVALUATOR side is not vacuous either: the bridge fires on a real parsed shape. -/
theorem valN_sum_shr_succ_is_satisfiable (de : DefEnv) (fuel : Nat) :
    SExpr.evalF de fuel { (default : Ctx) with vars := [("n", ((11 : ℕ) : ℂ))] }
        (SExpr.sum "i" (SExpr.lit 4) (SExpr.shr (.var "n") (SExpr.add (.var "i") (.lit 1))))
      = ((8 : Nat) : ℂ) := by
  rw [valN_sum_shr_succ de fuel _ "i" (SExpr.lit 4) (.var "n") 11 4
        (evalF_lit_any _ _ _ _)
        (fun k => by simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar])
        (by norm_num)]
  norm_num [binWeight]

/-! ### §8b″ `w(n)` as the `.prog` actually writes it — and the three carry-tree sums

§8b′ names the closed form `binWeight` on the LEAN side and says, correctly, that `w` is not a
grammar leaf.  What it did not supply is the bridge to the way a `.prog` is FORCED to write the
weight: `define wgt(n) = popCount(n, n)` over the corpus-wide `popCount` — i.e. `Σ i < n . bit(n,i)`
— because that is the only popcount the grammar has.  `Audit/CainXu2026/ResourceProof.lean` §13
already transports `popCount(X,N)` through `evalF`; what was missing, and is supplied here, is that
**`popCount n n` and `binWeight n` are the same natural number**, so a Draper line written in
`wgt(n)` and a Σ-of-shifts produced by a loop meet.

AND THE THREE SUMS THE CARRY TREE ACTUALLY PRODUCES.  Draper's reversible carry-status circuit
(`log-adder.tex:370/379/389`) is three round families whose trip counts are
`⌊n/2ˢ⌋ − 1`, `⌊n/2ˢ⌋` and `⌈⌊n/2ˢ⌋/2⌉ − 1`; the closed forms are `n − w(n) − ⌊log n⌋`,
`n − w(n)` and `n − ⌊log n⌋ − 1`.  All three are stated ADDITIVELY below — `A + w(n) + lg = n`
rather than `A = n − w(n) − lg` — because ℕ monus is not what a `resource` line means: the line is
read through `toI` into ℤ, and the additive form is the one that `push_cast` can move across that
boundary without a side condition.  That choice is load-bearing, not cosmetic.

THE HYPOTHESIS IS ALWAYS `2^lg ≤ n < 2·2^lg`, which is exactly the `requires` every QCLA gadget
in `CainXu2026.prog` carries, and it PINS `lg = ⌊log₂ n⌋` (`log_eq_of_pow_le` below).  Nothing
here needs a caller-supplied log to be honest. -/

/-- `Σ_{k<b} [bit k of s] = w(s)` once `b` is past the top set bit.  The induction peels at the
    BOTTOM (`Finset.sum_range_succ'`) because `Nat.digits` recurses on `s / 2`, not on `s`'s top
    bit; a tail peel cannot take the step. -/
theorem sumbits_eq_binWeight : ∀ (b s : Nat), s < 2 ^ b →
    (∑ k ∈ Finset.range b, (if s.testBit k then 1 else 0)) = binWeight s := by
  intro b
  induction b with
  | zero => intro s hs; interval_cases s; simp [binWeight]
  | succ m ih =>
      intro s hs
      rw [Finset.sum_range_succ']
      have hd : s / 2 < 2 ^ m := by rw [pow_succ] at hs; omega
      simp only [fun k => Nat.testBit_succ s k]
      rw [ih (s / 2) hd]
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · simp [binWeight]
      · have hb0 : (if s.testBit 0 then 1 else 0) = s % 2 := by
          rcases Nat.even_or_odd s with he | ho
          · simp [Nat.testBit_zero, Nat.even_iff.mp he]
          · simp [Nat.testBit_zero, Nat.odd_iff.mp ho]
        have hbw : binWeight s = s % 2 + binWeight (s / 2) := by
          conv_lhs => rw [binWeight, Nat.digits_def' (by norm_num : (1 : Nat) < 2) hs0]
          simp [binWeight]
        rw [hb0, hbw]; omega

/-- `Σ_{k<m} [bit k of s]` IS the corpus `popCount` — the `Finset` form `evalF` hands back. -/
theorem sum_testBit_eq_popCount (s : Nat) : ∀ m,
    (∑ k ∈ Finset.range m, (if s.testBit k then 1 else 0)) = popCount s m := by
  intro m
  induction m with
  | zero => simp [popCount]
  | succ p ih => rw [Finset.sum_range_succ, ih, popCount_succ]

/-- the same sum over a `List.range`. -/
theorem list_sum_testBit_eq_popCount (s : Nat) : ∀ m,
    ((List.range m).map (fun j => if s.testBit j then 1 else 0)).sum = popCount s m := by
  intro m
  induction m with
  | zero => simp [popCount]
  | succ p ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, popCount_succ]
      simp

/-- **THE BRIDGE: the corpus `popCount` IS `binWeight`** whenever the window is past the
    top set bit. -/
theorem popCount_eq_binWeight (s b : Nat) (h : s < 2 ^ b) : popCount s b = binWeight s := by
  rw [← sum_testBit_eq_popCount, sumbits_eq_binWeight b s h]

/-- **…AND AT THE `.prog`'s OWN WINDOW.**  `define wgt(n) = popCount(n, n)`: every set bit
    of `n` sits strictly below index `n`, so the corpus definition is Draper's `w` exactly. -/
theorem wgt_eq_binWeight (n : Nat) : popCount n n = binWeight n :=
  popCount_eq_binWeight n n Nat.lt_two_pow_self

/-- **THE ADDITIVE FORM OF §8b′'s IDENTITY, AT THE BOUND A LOOP ACTUALLY RUNS TO.**
    `n < 2^(b+1)` — one weaker than `sum_shr_eq_sub_binWeight`'s — because a carry tree over an
    `n`-bit register runs `⌊log n⌋` rounds, not `⌊log n⌋ + 1`, and the last term is already `0`. -/
theorem sum_shr_add_binWeight (n b : Nat) (hb : n < 2 ^ (b + 1)) :
    (∑ i ∈ Finset.range b, n / 2 ^ (i + 1)) + binWeight n = n := by
  have h := sum_shr_eq_sub_binWeight n (b + 1) hb
  rw [Finset.sum_range_succ, Nat.div_eq_of_lt hb] at h
  have := binWeight_le n
  omega

/-- `2^lg ≤ n < 2·2^lg` PINS the log — so a gadget's `lg` parameter is not a second, independent
    quantity and `ilog2 n` may be rewritten to it. -/
theorem log_eq_of_pow_le (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    Nat.log 2 n = lg :=
  Nat.log_eq_of_pow_le_of_lt_pow hlo (by rw [pow_succ]; omega)

/-- `Σ (f k − 1) + m = Σ f k` on a family with no empty cell — the ℕ-monus-free way to say that
    a round family's trip count is "one fewer than the shift".  Stated additively for the reason
    §8b″'s header gives. -/
theorem sum_sub_one (f : Nat → Nat) : ∀ m, (∀ k, k < m → 1 ≤ f k) →
    (∑ k ∈ Finset.range m, (f k - 1)) + m = ∑ k ∈ Finset.range m, f k := by
  intro m
  induction m with
  | zero => simp
  | succ p ih =>
      intro h
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih (fun k hk => h k (by omega))]
      have := h p (by omega)
      omega

/-- `⌈⌊n/2ᵏ⌋/2⌉ = ⌊n/2^(k+1)⌋ + [bit k of n]` — the C-round trip count, split into the part the
    weight identity eats and the part the popcount does.  `(m+1)/2` is a CEILING written the way
    the `.prog` must write it (the grammar has `//` and no `⌈⌉`). -/
theorem half_succ_shr (n k : Nat) :
    (n / 2 ^ k + 1) / 2 = n / 2 ^ (k + 1) + (if n.testBit k then 1 else 0) := by
  have hdd : n / 2 ^ k / 2 = n / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hb : (if n.testBit k then (1 : Nat) else 0) = n / 2 ^ k % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : n / 2 ^ k % 2 = 1
    · simp [h]
    · have h0 : n / 2 ^ k % 2 = 0 := by omega
      simp [h0]
  rw [hb, ← hdd]; omega

/-- the popcount BELOW the top bit is `w(n) − 1`: bit `lg` is set and nothing above it is. -/
theorem popCount_below_top (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    popCount n lg + 1 = binWeight n := by
  have h1 : popCount n (lg + 1) = binWeight n :=
    popCount_eq_binWeight n (lg + 1) (by rw [pow_succ]; omega)
  have hbit : n.testBit lg = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,
        show n / 2 ^ lg = 1 from Nat.div_eq_of_lt_le (by simpa using! hlo) (by omega)]
    simp
  rw [popCount_succ, hbit] at h1
  simpa using! h1

/-- **DRAPER'S P-ROUNDS SUM** — `log-adder.tex:370`, *"The total number of gates is thus
    n − w(n) − ⌊log n⌋."*  The circuit runs levels `s = 1 … lg−1`, level `s` contributing
    `⌊n/2ˢ⌋ − 1` Toffolis. -/
theorem draperPSum (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    (∑ k ∈ Finset.range (lg - 1), (n / 2 ^ (k + 1) - 1)) + binWeight n + lg = n := by
  cases lg with
  | zero =>
      simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.zero_add]
      simp only [pow_zero] at hlo hhi
      interval_cases n
      simp [binWeight]
  | succ m =>
      have hcell : ∀ k, k < m → 1 ≤ n / 2 ^ (k + 1) := fun k hk =>
        (Nat.one_le_div_iff (Nat.two_pow_pos _)).mpr
          (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo)
      have hs := sum_sub_one (fun k => n / 2 ^ (k + 1)) m hcell
      simp only [Nat.add_sub_cancel] at hs ⊢
      have htot := sum_shr_add_binWeight n (m + 1) (by rw [pow_succ]; omega)
      rw [Finset.sum_range_succ,
          show n / 2 ^ (m + 1) = 1 from
            Nat.div_eq_of_lt_le (by simpa using! hlo) (by rw [pow_succ] at hhi ⊢; omega)] at htot
      omega

/-- **DRAPER'S G-ROUNDS SUM** — `log-adder.tex:379`, *"The total number of gates is
    n − w(n)."*  Levels `s = 1 … lg`, level `s` contributing `⌊n/2ˢ⌋`. -/
theorem draperGSum (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    (∑ k ∈ Finset.range lg, n / 2 ^ (k + 1)) + binWeight n = n :=
  sum_shr_add_binWeight n lg (by rw [pow_succ]; omega)

/-- **DRAPER'S C-ROUNDS SUM** — `log-adder.tex:389`, *"The total number of gates is
    n − ⌊log n⌋ − 1."*  THE WEIGHT CANCELS: the shift half contributes `n − w(n)` and the
    ceiling half contributes `w(n) − 1`, so this round family alone is weight-free.  That
    cancellation is why the composite `4n − 3w(n) − 3⌊log n⌋ − 1` has a `3` and not a `4`. -/
theorem draperCSum (n lg : Nat) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    (∑ k ∈ Finset.range lg, ((n / 2 ^ k + 1) / 2 - 1)) + lg + 1 = n := by
  have hcell : ∀ k, k < lg → 1 ≤ (n / 2 ^ k + 1) / 2 := by
    intro k hk
    have h2 : 2 ≤ n / 2 ^ k :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr
        (by calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
              _ ≤ 2 ^ lg := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ ≤ n := hlo)
    omega
  have hs := sum_sub_one (fun k => (n / 2 ^ k + 1) / 2) lg hcell
  simp only at hs
  have hsplit : (∑ k ∈ Finset.range lg, ((n / 2 ^ k + 1) / 2))
      = (∑ k ∈ Finset.range lg, n / 2 ^ (k + 1))
        + (∑ k ∈ Finset.range lg, (if n.testBit k then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => half_succ_shr n k)
  rw [sum_testBit_eq_popCount] at hsplit
  have hg := draperGSum n lg hlo hhi
  have hp := popCount_below_top n lg hlo hhi
  omega

/-- **ANTI-VACUITY FOR §8b″, AT A WIDTH WHERE ALL THREE FAMILIES DIFFER.**  `n = 11`,
    `lg = 3` (`8 ≤ 11 < 16`): `w = 3`, so P `= 11 − 3 − 3 = 5`, G `= 11 − 3 = 8`,
    C `= 11 − 3 − 1 = 7`, and the composite `2·5 + 8 + 7 = 25 = 4·11 − 3·3 − 3·3 − 1`.
    Every one of the three is a different number, and the `wgt`/`binWeight` bridge is exercised
    on the same width. -/
theorem draperSums_at_eleven :
    (∑ k ∈ Finset.range 2, (11 / 2 ^ (k + 1) - 1)) = 5
    ∧ (∑ k ∈ Finset.range 3, 11 / 2 ^ (k + 1)) = 8
    ∧ (∑ k ∈ Finset.range 3, ((11 / 2 ^ k + 1) / 2 - 1)) = 7
    ∧ popCount 11 11 = 3 ∧ binWeight 11 = 3
    ∧ 2 * 5 + 8 + 7 = 4 * 11 - 3 * 3 - 3 * 3 - 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- …and the three closed forms really are what §8b″ claims at that point, THROUGH the additive
    statements rather than by re-deciding them. -/
theorem draperSums_at_eleven_via_the_theorems :
    (∑ k ∈ Finset.range (3 - 1), (11 / 2 ^ (k + 1) - 1)) + binWeight 11 + 3 = 11
    ∧ (∑ k ∈ Finset.range 3, 11 / 2 ^ (k + 1)) + binWeight 11 = 11
    ∧ (∑ k ∈ Finset.range 3, ((11 / 2 ^ k + 1) / 2 - 1)) + 3 + 1 = 11 :=
  ⟨draperPSum 11 3 (by norm_num) (by norm_num),
   draperGSum 11 3 (by norm_num) (by norm_num),
   draperCSum 11 3 (by norm_num) (by norm_num)⟩

/-- **THE ANTI-VACUITY WITNESS for §8** (`unsatisfiable-hypothesis-passes-every-gate`).
    `valN_iteCmp_eq` is the only rule here with IMPLICATION hypotheses, and a rule whose two branch
    obligations could never both be met would prove nothing and still go green.  This is a real
    instance with both discharged. -/
theorem valN_is_satisfiable (de : DefEnv) (fuel : Nat) (c : Ctx) :
    SExpr.evalF de fuel c (SExpr.iteCmp CmpOp.eq (.lit 1) (.lit 1) (.lit 7) (.lit 7))
      = ((7 : Nat) : ℂ) :=
  valN_iteCmp_eq de fuel c _ _ _ _ 1 1 7 (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
    (fun _ => evalF_lit_any _ _ _ _) (fun _ => evalF_lit_any _ _ _ _)

/-! ### §8c The array-Σ bridge — a `Σ` whose cell reads a table, over any `DefEnv`

**THE PREMISE THIS SECTION WAS BUILT ON WAS ALREADY FALSE, AND THAT IS THE FINDING.**  Three
separate handoffs carried *"`ge2021Unlookup`, `maskedPhaseFlips` and `cliffQROM`'s entries evaluate a
`Σ` over an ARRAY read (`T`/`Tbar`), which needs the `.idx` arm of `evalF_sum_nat` bridged to
`GPred.testBit` on the circuit side — a real gap, not effort."*  **THERE IS NO SUCH GAP AND THERE
NEVER WAS.**  `evalF_idx_any` (`QParamEval` §1), `bit_value_gen` (§8a) and `valN_sum` (§8b) already
compose to exactly that bridge, and `v_leaf` in `FormalRV/Arithmetic/Corpus/CorpusArithResourceBabbushQROM.lean`
already spends the composition on a real `T` read.  What was missing was not a RULE but a NAME: the
composition had to be re-derived by hand, at a hard-wired `Ctx`, in every lane that wanted it
(`GidneyEkera2021/ResourceProof.lean` §13 and §15a are two such derivations, ~60 lines each).

**THIS SECTION IS THE NAME.**  It adds no mathematics — every step below is a `rw` through §8a/§8b
— and it is stated `DefEnv`-general AND `Ctx`-general so a lane supplies only (a) its table and
(b) its row index, exactly as §0 of `CorpusArithResourceSmall` does for `popc`.

**`ArrEnv` AND `Ctx.arrs` ARE DIFFERENT OBJECTS AND THIS SECTION DOES NOT CONFLATE THEM.**  The
CIRCUIT reads a table through `ArrEnv = List (String × (ℕ → ℕ))` and branches on `GPred.testBit`;
the SPEC reads it through `Ctx.arrs = List (String × (ℕ → ℂ))` and sums `bit(e,k)` in ℂ.  Everything
below is on the **SPEC** side only.  `harr` is the single place the lane's `tb : ℕ → ℕ` enters here,
and a column is the claim that the SAME `tb` also satisfies the circuit's `aenv.find?` hypothesis —
two obligations, deliberately not one.

**`harr` IS LOAD-BEARING AND ITS ABSENCE IS SILENT.**  `Binding.ctxOf` builds `vars` only, so
`Ctx.arrs = []` and `lookupArr` returns the constant `0`.  A column proved in that context reads
every `A[…]` as `0`, collapses the `Σ`, and asserts a SMALLER, FALSE number that no build flags.
`arrRowPop_is_not_table_blind` below is the check that this cannot pass unnoticed.

**THE FUEL GROWS BY ONE, NOT TWO.**  `.sum` is fuel-transparent (only `.app` consumes), so the
single `bit` application is the whole cost — unlike §0's `popc`, which pays a second unit for its
own `.app`. -/

/-- one row of a table, popcounted over a window — the ℕ-side name for what §8c's `Σ` reads to. -/
def arrRowPop (tb : Nat → Nat) (row w : Nat) : Nat :=
  ∑ k ∈ Finset.range w, bitN (tb row) k

/-- **A TABLE SURVIVES EVERY BINDER A `Σ` INTRODUCES.**  `withVar` touches `vars` only, so the
    `arrs` field — and hence `lookupArr` — is untouched.  Needed because §8c's `harr` is stated at
    the OUTER context and spent under the binder. -/
@[simp] theorem lookupArr_withVar (c : Ctx) (v : String) (x : ℂ) (nm : String) :
    (c.withVar v x).lookupArr nm = c.lookupArr nm := rfl

/-- **`Σ v < B . bit(A[ie], v)` IS THE POPCOUNT OF ROW `ie`**, over ANY `DefEnv` declaring
`bit` and ANY `Ctx` carrying the table.

`hie` is the clause that does the real work: it demands the index expression `ie` read to the
SAME row `row` at every trip — i.e. that `ie` does NOT depend on the binder `v`.  A `Σ` whose array
index moves with its own binder is a DIFFERENT quantity (a diagonal, not a row) and this rule must
not close it; `valN_sum_bit_idx_refuses_a_moving_index` is that negative control, and it fails on
`hie` specifically rather than on any syntactic mismatch. -/
theorem valN_sum_bit_idx (de : DefEnv)
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (v arr : String) (bd ie : SExpr) (n row : Nat) (tb : Nat → Nat)
    (hbd : SExpr.evalF de (F+1) c bd = (n : ℂ))
    (harr : ∀ j, c.lookupArr arr j = ((tb j : Nat) : ℂ))
    (hie : ∀ k : Nat, k < n →
      toN (SExpr.evalF de F (c.withVar v ((k : Nat) : ℂ)) ie) = row) :
    SExpr.evalF de (F+1) c (SExpr.sum v bd (SExpr.app "bit" [SExpr.idx arr ie, .var v]))
      = ((arrRowPop tb row n : Nat) : ℂ) := by
  rw [valN_sum de (F+1) c v bd _ n (fun k => bitN (tb row) k) hbd
        (fun k hk => bit_value_gen de hlkB F (c.withVar v ((k : Nat) : ℂ))
          (SExpr.idx arr ie) (.var v) (tb row) k
          (by rw [evalF_idx_any, hie k hk]; exact harr row)
          (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))),
      foldl_range_add_eq_sum]
  rfl

/-- **THE DOUBLE ARRAY-Σ** — `Σ vO < BO . (Σ vI < BI . bit(A[ie], vI))`, the shape a
WINDOWED table lookup's `clifford` line actually has (`czMasked`, `cliffQROM`).

The inner index `ie` may depend on the OUTER binder — that is the point: `rowf m` is the row trip
`m` reads.  It may NOT depend on the inner binder, for the reason `valN_sum_bit_idx` gives. -/
theorem valN_sum_sum_bit_idx (de : DefEnv)
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (vO vI arr : String) (bdO bdI ie : SExpr)
    (nO nI : Nat) (rowf : Nat → Nat) (tb : Nat → Nat)
    (hbdO : SExpr.evalF de (F+1) c bdO = (nO : ℂ))
    (hbdI : ∀ m : Nat, m < nO →
      SExpr.evalF de (F+1) (c.withVar vO ((m : Nat) : ℂ)) bdI = (nI : ℂ))
    (harr : ∀ j, c.lookupArr arr j = ((tb j : Nat) : ℂ))
    (hie : ∀ m : Nat, m < nO → ∀ k : Nat, k < nI →
      toN (SExpr.evalF de F ((c.withVar vO ((m : Nat) : ℂ)).withVar vI ((k : Nat) : ℂ)) ie)
        = rowf m) :
    SExpr.evalF de (F+1) c
        (SExpr.sum vO bdO (SExpr.sum vI bdI (SExpr.app "bit" [SExpr.idx arr ie, .var vI])))
      = (((∑ m ∈ Finset.range nO, arrRowPop tb (rowf m) nI : Nat)) : ℂ) := by
  rw [valN_sum de (F+1) c vO bdO _ nO (fun m => arrRowPop tb (rowf m) nI) hbdO
        (fun m hm => valN_sum_bit_idx de hlkB F (c.withVar vO ((m : Nat) : ℂ)) vI arr bdI ie
          nI (rowf m) tb (hbdI m hm) (fun j => harr j) (fun k hk => hie m hm k hk)),
      foldl_range_add_eq_sum]

/-! #### §8c′ The sanity checks and the negative controls

Two controls in this campaign were "refused" for a SYNTAX error, never reached the clause under
test, and printed green anyway.  Each control below therefore asserts **which** clause fired. -/

/-- the probe table: row `0` is `7 = 111₂`, every other row is empty.  Chosen so the DIAGONAL read
    (`1`) equals NO row's popcount (`3`, `0`, `0`) — a bit-symmetric or constant table would let the
    negative control pass by coincidence. -/
def nqProbe : Nat → Nat := fun j => if j = 0 then 7 else 0

/-- SANITY, AT THREE CONCRETE WIDTHS.  `arrRowPop` counts the window, not the whole row: row `0`
    of `nqProbe` has three set bits, so widths `1`/`2`/`3` read `1`/`2`/`3`. -/
theorem arrRowPop_at_three_widths :
    arrRowPop nqProbe 0 1 = 1 ∧ arrRowPop nqProbe 0 2 = 2 ∧ arrRowPop nqProbe 0 3 = 3 :=
  ⟨by decide, by decide, by decide⟩

/-- **NEGATIVE CONTROL 1 — THE TABLE-BLIND READING IS A DIFFERENT NUMBER.**  This is the
    `ctxOf`-alone defect §8c's header warns about, made numeric: had `harr` been dischargeable
    against an empty `Ctx.arrs`, the column would assert `0` where the truth is `3`. -/
theorem arrRowPop_is_not_table_blind :
    arrRowPop (fun _ => 0) 0 3 = 0 ∧ arrRowPop nqProbe 0 3 = 3
      ∧ arrRowPop (fun _ => 0) 0 3 ≠ arrRowPop nqProbe 0 3 :=
  ⟨by decide, by decide, by decide⟩

/-- **NEGATIVE CONTROL 2a — A MOVING INDEX IS NOT ANY ROW.**  The diagonal
    `Σ k < 3 . bit(A[k], k)` reads `1` on `nqProbe`, and `1` is not the popcount of ANY row in the
    window.  So `valN_sum_bit_idx`'s CONCLUSION is false for every `row` here — the rule had better
    be inapplicable, and 2b says exactly which hypothesis makes it so. -/
theorem diagonal_is_no_row_of_nqProbe :
    (∑ k ∈ Finset.range 3, bitN (nqProbe k) k) = 1
      ∧ ∀ row, row < 3 → (∑ k ∈ Finset.range 3, bitN (nqProbe k) k) ≠ arrRowPop nqProbe row 3 := by
  refine ⟨by decide, ?_⟩
  intro row hrow
  interval_cases row <;> decide

/-- **NEGATIVE CONTROL 2b — AND THE CLAUSE THAT FIRES IS `hie`.**  For the moving index
    `ie = .var v` there is NO `row` satisfying `valN_sum_bit_idx`'s `hie`, so the rule cannot be
    applied at all.  This is the assertion that the refusal is on the clause under test and not on
    a syntactic mismatch: the statement below IS `hie`, instantiated, and it is refuted. -/
theorem valN_sum_bit_idx_refuses_a_moving_index (de : DefEnv) (F : Nat) (c : Ctx) (v : String) :
    ¬ ∃ row : Nat, ∀ k : Nat, k < 3 →
        toN (SExpr.evalF de F (c.withVar v ((k : Nat) : ℂ)) (SExpr.var v)) = row := by
  rintro ⟨row, h⟩
  have e : ∀ k : Nat, toN (SExpr.evalF de F (c.withVar v ((k : Nat) : ℂ)) (SExpr.var v)) = k := by
    intro k
    rw [valN_var de F _ v k (by simp [Ctx.withVar, Ctx.lookupVar])]
    exact toN_natCast k
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num)
  rw [e 0] at h0; rw [e 1] at h1
  omega

/-- ANTI-VACUITY — §8c FIRES ON A REAL PARSED SHAPE and returns the RIGHT number (`3`, not `0`).
    A rule no instance can meet proves nothing. -/
theorem valN_sum_bit_idx_is_satisfiable (de : DefEnv)
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) :
    SExpr.evalF de (F+1)
        { (default : Ctx) with arrs := [("A", fun j => ((nqProbe j : Nat) : ℂ))] }
        (SExpr.sum "m" (SExpr.lit 3) (SExpr.app "bit" [SExpr.idx "A" (SExpr.lit 0), .var "m"]))
      = ((3 : Nat) : ℂ) := by
  rw [valN_sum_bit_idx de hlkB F _ "m" "A" (SExpr.lit 3) (SExpr.lit 0) 3 0 nqProbe
        (evalF_lit_any _ _ _ _)
        (fun j => by simp [Ctx.lookupArr])
        (fun k _ => by rw [evalF_lit_any de F _ 0]; exact toN_natCast 0)]
  rw [show arrRowPop nqProbe 0 3 = 3 from by decide]

end FormalRV.QParamSpec.BasisRail
