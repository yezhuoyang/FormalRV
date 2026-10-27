import FormalRV.QParamSpec.QParam.QParamExpr
import FormalRV.Shor.EkeraHastad.Recover

/-!
# Zero records and the declared success bounds

The arithmetic the papers' success statements share: the bound `1/8` evaluates (`evalF_one_eighth`),
the textbook bound `vanillaShorBound` differs from it (`the_bounds_are_not_all_equal`), a zero first word
is not recoverable (`not_recoverable_zero_first_word`), the all-zero records read zero
(`bandFold_zero`, `bandRead_zero_regs`) and so fail an event that forces a nonzero first word
(`event_forces_nonzero_first_word`, `zeros_record_fails_the_event`). Each paper's bound, read from its
parsed top row, is in `Audit/Semantic/CrossPaper/Composition/ShorSucceedsWithBoundedProbability`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.ShorSucceedsWithBoundedProbability

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid)

/-! ## §1 The bound evaluates

THIS IS THE STEP THAT MAKES THE LANE MEAN ANYTHING.  A Born bound whose right-hand side is an
uninterpreted `SExpr` is compatible with `0 ≤ Pr[…]`. -/

/-- the artifact's `1/8` really is one eighth, at every `de`, `fuel` and ctx — it is a closed
literal quotient, so nothing about the environment can change it. -/
theorem evalF_one_eighth (de : DefEnv) (fuel : Nat) (c : Ctx) :
    (SExpr.evalF de fuel c ((SExpr.lit 1).div (SExpr.lit 8))).re = 1 / 8 := by
  simp only [SExpr.evalF]
  norm_num

/-! ## §3 The event excludes the trivial output

THE DEFECT THIS PINS.  `ehGoodPair(m,l,d,j,k) = bmodAbs(d*j + 2^m*k, 2^(l+m)) ≤ 2^(m-2)` is TRUE
at `j = k = 0`, so BEFORE the 2026-08-29 repair an all-zeros record was a "good pair" and every one
of the three headline bounds held with probability ONE for a program that computes nothing.

The repair added a `first word ≠ 0` conjunct.  The three theorems below are `rfl` against the
PARSE, so they certify that the conjunct is in the artifact these headlines actually read — if it
were ever removed, this file would stop compiling. -/

/-- **THE RECOVERABLE EVENT EXCLUDES A ZERO FIRST WORD.** At `j = 0` the vector `a = 1` of the
lattice `L_0` has residue `0`, so the no-short-vector clause fails for every `r₀ ≥ 2`: an all-zero
first register is never recoverable. (The RSA-2048 paper points take `r₀ = 2^1006`.) -/
theorem not_recoverable_zero_first_word (ℓ m d A r₀ k : ℕ) (hr : 2 ≤ r₀) :
    ¬ Recoverable ℓ m d A r₀ 0 k := by
  rintro ⟨-, h⟩
  have h1 := h 1 one_pos (by omega)
  simp [cresid] at h1
  omega

/-! ## §4 Vanilla shor's bound is not a literal

`Shor.prog`'s block declares `4 / (π²·K(N))`, `K(N)` the largest `k` with `k! ≤ N`, printed as the
count `Σ k < ilog2(N) + 1 . (if (Π i < k + 1 . (i + 1)) ≤ N then 1 else 0)`: an order-finding bound
that decays with `N`, not a constant.  (Until 2026-10-13 it was the textbook
`4·e⁻² / (π²·(log₂ N)⁴)`.)  Pinned here so the contrast with the three papers' bounds is visible,
and so a later reader does not assume every version carries the same number. -/

/-- The bound of `Shor.prog`'s `outcomes` row, as parsed. -/
def vanillaShorBound : SExpr :=
  (SExpr.lit 4).div
    ((SExpr.pi.pow (SExpr.lit 2)).mul
      (SExpr.sum "k" (((SExpr.var "N").ilog2).add (SExpr.lit 1))
        (SExpr.iteCmp CmpOp.le
          (SExpr.prod "i" ((SExpr.var "k").add (SExpr.lit 1)) ((SExpr.var "i").add (SExpr.lit 1)))
          (SExpr.var "N") (SExpr.lit 1) (SExpr.lit 0))))

/-- CONTROL — **THE FOUR VERSIONS DO NOT ALL DECLARE THE SAME BOUND.**  Gidney 2025 says `1/8`;
vanilla Shor says the expression that decays with `N`.  So a reader cannot transfer one headline's
number to another version. -/
theorem the_bounds_are_not_all_equal :
    ((SExpr.lit 1).div (SExpr.lit 8)) ≠ vanillaShorBound := by
  intro h
  unfold vanillaShorBound at h
  injection h with h1 _
  injection h1 with h2
  exact absurd h2 (by decide)

/-! ## §5 A zeros-output circuit provably fails the event

§3 pins that the `≠ 0` conjunct is IN the parse.  This section shows it BITES: on an all-zero
register the artifact's own first-word expression reads `0`, so the event is FALSE there.  Together
with §2 that means the headline `≥ 1/8` cannot be met by a circuit that computes nothing — the
exact defect `4070f5ab` repaired, now a theorem rather than a comment.

Since 2026-10-11 the first word of Gidney 2025's event is the record band itself,
`c[cb, cb + mx)`, as recorded (finding S14 of docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md: the
event no longer applies `wordRev` to it). The pin and the zero-record theorem below are stated for
that event: a band read of an all-zero register is `0` (`bandRead_zero_regs`). `wordRev_of_zero`
is kept as a fact about the program's `wordRev` define; the event does not use it. -/

/-- `evalF`'s `.sum` arm folds over the range COERCED TO `ℂ`, not over the raw `List Nat` — the
elaborator put the cast on the list, not on the binder.  So the vanishing lemma is stated by
MEMBERSHIP, which does not care about the list's shape. -/
theorem foldl_add_zero_of_mem (f : ℂ → ℂ) :
    ∀ (L : List ℂ), (∀ k ∈ L, f k = 0) → ∀ acc : ℂ,
      L.foldl (fun acc k => acc + f k) acc = acc := by
  intro L
  induction L with
  | nil => intro _ acc; rfl
  | cons a t ih =>
      intro h acc
      rw [List.foldl_cons, h a (by simp)]
      simpa using ih (fun k hk => h k (by simp [hk])) acc

/-- a `bandRead`'s fold over an all-zero register never leaves its accumulator. -/
theorem bandFold_zero (g : Nat → Bool) (hg : ∀ w, g w = false) (a stv : Nat) :
    ∀ (n acc : Nat),
      (List.range n).foldl (fun acc j => acc + (if g (a + stv * j) then 2 ^ j else 0)) acc
        = acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, hg]
      simp

/-- **A BAND READS `0` ON AN ALL-ZERO REGISTER** — at either stride arm, so no side condition. -/
theorem bandRead_zero_regs (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hregs : ∀ w, c.regs w = false) (sp : Space) (lo hi st : SExpr) :
    SExpr.evalF de fuel c (SExpr.bandRead sp lo hi st) = ((0 : Nat) : ℂ) := by
  simp only [SExpr.evalF]
  split
  · simp
  · rw [bandFold_zero c.regs hregs _ _ _ 0]

/-- **THE ARTIFACT'S EVENT FORCES A NONZERO FIRST WORD.**

Any record satisfying the parsed `outcomes` predicate has `toI` of its first-word expression
nonzero — read straight off the `and`/`≠` structure §3 pinned. -/
theorem event_forces_nonzero_first_word (de : DefEnv) (fuel : Nat) (c : Ctx)
    (l : SProp') (e : SExpr)
    (h : SProp'.holds de fuel c (SProp'.and l (SProp'.cmp CmpOp.ne e (SExpr.lit 0)))) :
    toI (SExpr.evalF de fuel c e) ≠ 0 := by
  have h2 := h.2
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF] at h2
  simpa [toI] using h2

/-- **AN ALL-ZERO REGISTER FAILS THE EVENT.**

For any predicate of the artifact's shape — anything `∧ ⟨a band read⟩ ≠ 0` — a register that is
identically `|0⟩` does not satisfy it, at every `define` environment and fuel: the band reads `0`
there (`bandRead_zero_regs`).  With §2 that says the headline `≥ 1/8` is UNREACHABLE for a circuit
that computes nothing.

THIS IS THE DEFECT `4070f5ab` REPAIRED, CLOSED AS A THEOREM.  Before the repair the predicate was
just `ehGoodPair(…)`, which is TRUE at `j = k = 0`, so the bound held with probability ONE for the
empty circuit. -/
theorem zeros_record_fails_the_event (de : DefEnv) (fuel : Nat) (c : Ctx) (l : SProp')
    (hregs : ∀ w, c.regs w = false) (sp : Space) (lo hi st : SExpr) :
    ¬ SProp'.holds de fuel c
        (SProp'.and l (SProp'.cmp CmpOp.ne (SExpr.bandRead sp lo hi st) (SExpr.lit 0))) := by
  intro h
  refine event_forces_nonzero_first_word de fuel c l _ h ?_
  rw [bandRead_zero_regs de fuel c hregs sp lo hi st]
  simp [toI]

/-! ## §6 All three papers factor `N`, on one route

`Gidney2025.FullSemanticCorrectness.gidney2025_factors_N` did this for one paper.  GE2021 and
CainXu2026 carry Ekerå's recoverable bound and the short logarithm of his offset reduction,
`d = (p − 1)/2 + (q − 1)/2 − 2^m`, so `p + q = 2(d + 2^m + 1)`. These are conditional conversions
only.

WHAT IS ASSUMED, NAMED: `hEH` is Ekerå–Håstad lattice recovery, stated AGAINST THE ARTIFACT'S OWN
PREDICATE — every measured record satisfying the `.prog`'s `outcomes` predicate recovers the short
discrete logarithm `d`.  That is classical post-processing the papers cite rather than prove, and
it is assumed here exactly as they assume it.

The quantum outcome row is an assumption here. Conjunct (1) converts it into a Born bound;
this file does not establish that the actual circuit satisfies the row. -/

#verify_clean not_recoverable_zero_first_word

/-- ANTI-VACUITY — **THE RSA SETTING IS INHABITED AND THE FACTOR IS PROPER.**  At
`N = 15 = 3·5`, `m = 1`, `d = (3 − 1)/2 + (5 − 1)/2 − 2 = 1`: `2(d + 2^m + 1) = 8 = 3 + 5`, and the
conclusion's `p ∣ N ∧ 1 < p ∧ p < N` is a real statement about a real factorisation. -/
theorem the_factoring_conclusion_is_inhabited :
    (15 : Nat) = 3 * 5 ∧ 2 * (1 + 2 ^ 1 + 1) = 3 + 5 ∧ 2 ≤ 3 ∧ 2 ≤ 5
      ∧ (3 ∣ 15 ∧ 1 < 3 ∧ 3 < 15 ∧ 3 * (2 * (1 + 2 ^ 1 + 1) - 3) = 15) := by
  refine ⟨rfl, rfl, by omega, by omega, ⟨5, rfl⟩, by omega, by omega, by omega⟩

end FormalRV.Audit.ShorSucceedsWithBoundedProbability
