/-
  FormalRV.Audit.ShorSucceedsWithBoundedProbability —
  ★★★★★★★★ **THE BOUND IS A NUMBER, AND THE EVENT IS A REAL CONSTRAINT.**

  `Audit/AllShorVersionsBornBound.lean` puts all four Shor versions on one route: a proved
  `outcomes` row unfolds to `(bound) ≤ Pr[the artifact's own predicate]`.  But there `bound` is
  EXISTENTIALLY QUANTIFIED, and an existential bound is compatible with `0 ≤ Pr[…]`, which says
  nothing at all.  This file removes both escapes:

    §1  the bound EVALUATES — `1/8` for all three papers, read off the parse;
    §2  the headline per paper, with `1/8` IN THE STATEMENT rather than a variable;
    §3  the event EXCLUDES THE TRIVIAL OUTPUT — the artifact's predicate carries the
        `first word ≠ 0` conjunct, so a circuit that outputs zeros cannot satisfy it;
    §4  vanilla Shor's bound is not a literal, and is positive.

  ⚠⚠ WHY §3 EXISTS AT ALL.  Until 2026-08-29 all three papers' top-level `outcomes` were satisfied
  by a circuit that outputs zeros: `ehGoodPair(m,l,d,0,0)` is TRUE (`bmodAbs(0,n) = 0`), so
  `Pr[good] ≥ 1/8` held with probability ONE for a program computing nothing.  `4070f5ab` repaired
  the `.prog` text.  §3 pins that the repair is IN the artifact these theorems read — a `rfl`
  against the parse, so it cannot drift back out unnoticed.

  ⚠ WHAT IS STILL OPEN.  `hMeasuredOutcomesRow` — the artifact's `outcomes` row — is a HYPOTHESIS here, as it is
  in `AllShorVersionsBornBound`.  Discharging it is the quantum analysis, and for Gidney 2025
  `FullSemanticCorrectness.PaperAssumptionLedger` names what the paper itself assumes to get there.
  These theorems say exactly: IF the artifact meets its own `outcomes` row, THEN the success
  probability is at least the stated number, for the event the artifact itself names.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.AllShorVersionsBornBound
import FormalRV.Audit.Gidney2025.Resource.Adders
import FormalRV.Audit.Gidney2025.FullSemanticCorrectness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.ShorSucceedsWithBoundedProbability

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Audit.Gidney2025.ResourceProof (gTopReq)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geTopReq)
open FormalRV.Audit.CainXu2026.ProgramProof (cxTopReq)
open FormalRV.QParamSpec.CorpusShor (shShorReq)
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gBit_app_value)

/-! ## §1 THE BOUND EVALUATES

⚠ THIS IS THE STEP THAT MAKES THE LANE MEAN ANYTHING.  A Born bound whose right-hand side is an
uninterpreted `SExpr` is compatible with `0 ≤ Pr[…]`. -/

/-- ★ the artifact's `1/8` really is one eighth, at every `de`, `fuel` and ctx — it is a closed
literal quotient, so nothing about the environment can change it. -/
theorem evalF_one_eighth (de : DefEnv) (fuel : Nat) (c : Ctx) :
    (SExpr.evalF de fuel c ((SExpr.lit 1).div (SExpr.lit 8))).re = 1 / 8 := by
  simp only [SExpr.evalF]
  norm_num

/-- ★ **GIDNEY 2025's DECLARED BOUND IS `1/8`** — `rfl` against the parse. -/
theorem g25_bound_is_one_eighth :
    ∃ (pr : SProp'),
      gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, rfl⟩

/-- ★ **GIDNEY–EKERÅ 2021's DECLARED BOUND IS `1/8`.** -/
theorem ge2021_bound_is_one_eighth :
    ∃ (pr : SProp'),
      geTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, rfl⟩

/-- ★ **CAIN–XU 2026's DECLARED BOUND IS `1/8`.** -/
theorem cx_bound_is_one_eighth :
    ∃ (pr : SProp'),
      cxTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, rfl⟩

/-! ## §2 ★★★★★★★★ THE HEADLINE, PER PAPER

The number `1/8` is now IN the statement.  `hMeasuredOutcomesRow` is the artifact's own `outcomes` row; everything
else is `rfl` off the parse. -/

/-- ★★★★★★★★ **GIDNEY 2025 SUCCEEDS WITH PROBABILITY AT LEAST `1/8`.**

Given the artifact's `outcomes` row, the LOWERED program's output state assigns Born probability at
least `1/8` to the event `70_Gidney2025.prog` itself names — the Ekerå–Håstad good pair with
nonzero first word. -/
theorem gidney2025_succeeds_with_probability_at_least_one_eighth
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hMeasuredOutcomesRow : specOutcomesOf gTopReq de fuel c dim C) :
    ∃ (pre : Assertion) (pr : SProp'),
      gTopReq.assumes = some pre
      ∧ gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have h := specOutcomesOf_born_bound_nil gTopReq de fuel c dim C _ _ _ rfl rfl rfl trivial
    hMeasuredOutcomesRow
  rwa [evalF_one_eighth] at h

/-- ★★★★★★★★ **GIDNEY–EKERÅ 2021 SUCCEEDS WITH PROBABILITY AT LEAST `1/8`.** -/
theorem ge2021_succeeds_with_probability_at_least_one_eighth
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hMeasuredOutcomesRow : specOutcomesOf geTopReq de fuel c dim C) :
    ∃ (pre : Assertion) (pr : SProp'),
      geTopReq.assumes = some pre
      ∧ geTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have h := specOutcomesOf_born_bound_nil geTopReq de fuel c dim C _ _ _ rfl rfl rfl trivial
    hMeasuredOutcomesRow
  rwa [evalF_one_eighth] at h

/-- ★★★★★★★★ **CAIN–XU 2026 SUCCEEDS WITH PROBABILITY AT LEAST `1/8`.** -/
theorem cainxu2026_succeeds_with_probability_at_least_one_eighth
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hMeasuredOutcomesRow : specOutcomesOf cxTopReq de fuel c dim C) :
    ∃ (pre : Assertion) (pr : SProp'),
      cxTopReq.assumes = some pre
      ∧ cxTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have h := specOutcomesOf_born_bound_nil cxTopReq de fuel c dim C _ _ _ rfl rfl rfl trivial
    hMeasuredOutcomesRow
  rwa [evalF_one_eighth] at h

/-! ## §3 THE EVENT EXCLUDES THE TRIVIAL OUTPUT

⚠⚠ THE DEFECT THIS PINS.  `ehGoodPair(m,l,d,j,k) = bmodAbs(d*j + 2^m*k, 2^(l+m)) ≤ 2^(m-2)` is TRUE
at `j = k = 0`, so BEFORE the 2026-08-29 repair an all-zeros record was a "good pair" and every one
of the three headline bounds held with probability ONE for a program that computes nothing.

★ The repair added a `first word ≠ 0` conjunct.  The three theorems below are `rfl` against the
PARSE, so they certify that the conjunct is in the artifact these headlines actually read — if it
were ever removed, this file would stop compiling. -/

/-- ★★ **GIDNEY 2025's EVENT CARRIES THE `≠ 0` CONJUNCT.** -/
theorem g25_event_excludes_zero_first_word :
    ∃ (l : SProp') (e : SExpr) (bnd : SExpr),
      gTopReq.outcomes
        = Outcomes.prPred (SProp'.and l (SProp'.cmp CmpOp.ne e (SExpr.lit 0))) CmpOp.ge bnd :=
  ⟨_, _, _, rfl⟩

/-- ★★ **GIDNEY–EKERÅ 2021's EVENT CARRIES IT TOO.** -/
theorem ge2021_event_excludes_zero_first_word :
    ∃ (l : SProp') (e : SExpr) (bnd : SExpr),
      geTopReq.outcomes
        = Outcomes.prPred (SProp'.and l (SProp'.cmp CmpOp.ne e (SExpr.lit 0))) CmpOp.ge bnd :=
  ⟨_, _, _, rfl⟩

/-- ★★ **AND CAIN–XU 2026's.** -/
theorem cx_event_excludes_zero_first_word :
    ∃ (l : SProp') (e : SExpr) (bnd : SExpr),
      cxTopReq.outcomes
        = Outcomes.prPred (SProp'.and l (SProp'.cmp CmpOp.ne e (SExpr.lit 0))) CmpOp.ge bnd :=
  ⟨_, _, _, rfl⟩

/-! ## §4 VANILLA SHOR'S BOUND IS NOT A LITERAL

`50_Shor.prog`'s block declares `4·e⁻² / (π²·(log₂ N)⁴)` — the textbook order-finding bound, not a
constant.  Pinned here so the contrast with the three papers' `1/8` is visible, and so a later
reader does not assume every version carries the same number. -/

theorem vanillaShor_bound_is_the_textbook_expression :
    ∃ (pr : SProp'),
      shShorReq.outcomes
        = Outcomes.prPred pr CmpOp.ge
            (((SExpr.lit 4).mul ((SExpr.neg (SExpr.lit 2)).exp)).div
              ((SExpr.pi.pow (SExpr.lit 2)).mul (((SExpr.var "N").ilog2).pow (SExpr.lit 4)))) :=
  ⟨_, rfl⟩

/-- ⚠ CONTROL — **THE FOUR VERSIONS DO NOT ALL DECLARE THE SAME BOUND.**  Three papers say `1/8`;
vanilla Shor says the `log`-decaying expression.  So a reader cannot transfer one headline's number
to another version. -/
theorem the_bounds_are_not_all_equal :
    ((SExpr.lit 1).div (SExpr.lit 8))
      ≠ (((SExpr.lit 4).mul ((SExpr.neg (SExpr.lit 2)).exp)).div
          ((SExpr.pi.pow (SExpr.lit 2)).mul (((SExpr.var "N").ilog2).pow (SExpr.lit 4)))) := by
  intro h
  exact SExpr.noConfusion h (fun h1 _ => SExpr.noConfusion h1)





/-! ## §5 ★★★★★★★★ A ZEROS-OUTPUT CIRCUIT PROVABLY FAILS THE EVENT

§3 pins that the `≠ 0` conjunct is IN the parse.  This section shows it BITES: on an all-zero
register the artifact's own first-word expression reads `0`, so the event is FALSE there.  Together
with §2 that means the headline `≥ 1/8` cannot be met by a circuit that computes nothing — the
exact defect `4070f5ab` repaired, now a theorem rather than a comment. -/

/-- ⚠ `evalF`'s `.sum` arm folds over the range COERCED TO `ℂ`, not over the raw `List Nat` — the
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

/-- ★★ **A BAND READS `0` ON AN ALL-ZERO REGISTER** — at either stride arm, so no side condition. -/
theorem bandRead_zero_regs (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hregs : ∀ w, c.regs w = false) (sp : Space) (lo hi st : SExpr) :
    SExpr.evalF de fuel c (SExpr.bandRead sp lo hi st) = ((0 : Nat) : ℂ) := by
  simp only [SExpr.evalF]
  split
  · simp
  · rw [bandFold_zero c.regs hregs _ _ _ 0]


/-- the `wordRev` define, read off the parse. -/
theorem gWordRev_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "wordRev") = some ("wordRev", d)
      ∧ d.params = ["n", "x"]
      ∧ d.body = SExpr.sum "i" (SExpr.var "n")
          ((SExpr.app "bit" [SExpr.var "x", SExpr.var "i"]).mul
            ((SExpr.lit 2).pow (((SExpr.var "n").sub (SExpr.lit 1)).sub (SExpr.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ **AND `wordRev` OF A ZERO WORD IS `0`.**

`wordRev(n, x) = Σ i < n . bit(x,i) * 2^(n-1-i)`, and at `x = 0` every `bit` vanishes. -/
theorem wordRev_of_zero (F : Nat) (c : Ctx) (N X : SExpr) (nv : Nat)
    (hN : SExpr.evalF gDefs (F + 1) c N = ((nv : Nat) : ℂ))
    (hX : SExpr.evalF gDefs (F + 1) c X = ((0 : Nat) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "wordRev" [N, X]) = 0 := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gWordRev_lookup
  rw [evalF_app_any gDefs (F + 1) c "wordRev" "wordRev" [N, X] d hfind, hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hN, hX]
  conv_lhs => rw [SExpr.evalF]
  refine foldl_add_zero_of_mem _ _ (fun k hk => ?_) 0
  simp at hk
  obtain ⟨a, _, rfl⟩ := hk
  conv_lhs => rw [SExpr.evalF]
  have hx : SExpr.evalF gDefs F
      ({ c with vars := [("n", ((nv : Nat) : ℂ)), ("x", ((0 : Nat) : ℂ))] ++ c.vars }.withVar "i"
        ((a : Nat) : ℂ)) (SExpr.var "x") = ((0 : Nat) : ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hi : SExpr.evalF gDefs F
      ({ c with vars := [("n", ((nv : Nat) : ℂ)), ("x", ((0 : Nat) : ℂ))] ++ c.vars }.withVar "i"
        ((a : Nat) : ℂ)) (SExpr.var "i") = ((a : Nat) : ℂ) :=
    valN_var _ _ _ _ _ rfl
  rw [gBit_app_value F _ _ _ 0 a hx hi]
  simp


/-- ★★★★★★★★ **THE ARTIFACT'S EVENT FORCES A NONZERO FIRST WORD.**

Any record satisfying the parsed `outcomes` predicate has `toI` of its first-word expression
nonzero — read straight off the `and`/`≠` structure §3 pinned. -/
theorem event_forces_nonzero_first_word (de : DefEnv) (fuel : Nat) (c : Ctx)
    (l : SProp') (e : SExpr)
    (h : SProp'.holds de fuel c (SProp'.and l (SProp'.cmp CmpOp.ne e (SExpr.lit 0)))) :
    toI (SExpr.evalF de fuel c e) ≠ 0 := by
  have h2 := h.2
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF] at h2
  simpa [toI] using h2


/-- ★★ **THE ARTIFACT'S FIRST WORD IS A `wordRev` OF A BAND READ** — `rfl` against the parse, so
the composite below is about the predicate `gTopReq` actually carries. -/
theorem g25_first_word_is_a_wordRev_of_a_band :
    ∃ (l : SProp') (NE : SExpr) (sp : Space) (lo hi st : SExpr) (bnd : SExpr),
      gTopReq.outcomes = Outcomes.prPred
        (SProp'.and l (SProp'.cmp CmpOp.ne
          (SExpr.app "wordRev" [NE, SExpr.bandRead sp lo hi st]) (SExpr.lit 0))) CmpOp.ge bnd :=
  ⟨_, _, _, _, _, _, _, rfl⟩

/-- ★★★★★★★★ **AN ALL-ZERO REGISTER FAILS THE EVENT.**

For any predicate of the artifact's shape — anything `∧ wordRev(N, ⟨a band read⟩) ≠ 0` — a register
that is identically `|0⟩` does not satisfy it.  With §2 that says the headline `≥ 1/8` is
UNREACHABLE for a circuit that computes nothing.

★ THIS IS THE DEFECT `4070f5ab` REPAIRED, CLOSED AS A THEOREM.  Before the repair the predicate was
just `ehGoodPair(…)`, which is TRUE at `j = k = 0`, so the bound held with probability ONE for the
empty circuit. -/
theorem zeros_record_fails_the_event (F : Nat) (c : Ctx) (l : SProp')
    (hregs : ∀ w, c.regs w = false)
    (NE : SExpr) (nv : Nat) (sp : Space) (lo hi st : SExpr)
    (hN : SExpr.evalF gDefs (F + 1) c NE = ((nv : Nat) : ℂ)) :
    ¬ SProp'.holds gDefs (F + 2) c
        (SProp'.and l (SProp'.cmp CmpOp.ne
          (SExpr.app "wordRev" [NE, SExpr.bandRead sp lo hi st]) (SExpr.lit 0))) := by
  intro h
  refine event_forces_nonzero_first_word gDefs (F + 2) c l _ h ?_
  rw [wordRev_of_zero F c NE _ nv hN (bandRead_zero_regs gDefs (F + 1) c hregs sp lo hi st)]
  simp [toI]


/-! ## §6 ★★★★★★★★ ALL THREE PAPERS FACTOR `N`, ON ONE ROUTE

`Gidney2025.FullSemanticCorrectness.gidney2025_factors_N` did this for one paper.  The other two
carry the SAME `outcomes` shape and the SAME `1/8`, so they take the same two steps — and the
number theory is literally the same lemma.

★ WHAT IS ASSUMED, NAMED: `hEH` is Ekerå–Håstad lattice recovery, stated AGAINST THE ARTIFACT'S OWN
PREDICATE — every measured record satisfying the `.prog`'s `outcomes` predicate recovers the short
discrete logarithm `d`.  That is classical post-processing the papers cite rather than prove, and
it is assumed here exactly as they assume it.

⚠ THE QUANTUM SIDE IS NOT ASSUMED AWAY: `hMeasuredOutcomesRow` is the artifact's own row, and it is CONSUMED by
conjunct (1).  Delete it and no Born bound is available from anywhere in this file. -/

open FormalRV.Audit.Gidney2025.FullSemanticCorrectness (factor_from_short_dlog) in
/-- ★★★★★★★★ **GIDNEY–EKERÅ 2021 FACTORS `N`, WITH PROBABILITY AT LEAST `1/8`.** -/
theorem ge2021_factors_N_with_probability_at_least_one_eighth
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hMeasuredOutcomesRow : specOutcomesOf geTopReq de fuel c dim C)
    (recover : Nat → Nat) (d : Nat) (N p q : Nat)
    (hN : N = p * q) (hd : d = p + q - 2) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ (pre : Assertion) (pr : SProp'),
      geTopReq.assumes = some pre
      ∧ geTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re
      ∧ ((∀ v : Nat,
            SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr →
            recover v = d) →
          ∀ v : Nat,
            SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr →
            p ∣ N ∧ 1 < p ∧ p < N ∧ p * (recover v - p + 2) = N) := by
  obtain ⟨pre, pr, hass, hout, hbound⟩ :=
    ge2021_succeeds_with_probability_at_least_one_eighth de fuel c dim C hMeasuredOutcomesRow
  refine ⟨pre, pr, hass, hout, hbound, ?_⟩
  intro hEH v hv
  rw [hEH v hv]
  exact factor_from_short_dlog N d p q hN hd hp hq

open FormalRV.Audit.Gidney2025.FullSemanticCorrectness (factor_from_short_dlog) in
/-- ★★★★★★★★ **CAIN–XU 2026 FACTORS `N`, WITH PROBABILITY AT LEAST `1/8`.** -/
theorem cainxu2026_factors_N_with_probability_at_least_one_eighth
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hMeasuredOutcomesRow : specOutcomesOf cxTopReq de fuel c dim C)
    (recover : Nat → Nat) (d : Nat) (N p q : Nat)
    (hN : N = p * q) (hd : d = p + q - 2) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ (pre : Assertion) (pr : SProp'),
      cxTopReq.assumes = some pre
      ∧ cxTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re
      ∧ ((∀ v : Nat,
            SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr →
            recover v = d) →
          ∀ v : Nat,
            SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr →
            p ∣ N ∧ 1 < p ∧ p < N ∧ p * (recover v - p + 2) = N) := by
  obtain ⟨pre, pr, hass, hout, hbound⟩ :=
    cainxu2026_succeeds_with_probability_at_least_one_eighth de fuel c dim C hMeasuredOutcomesRow
  refine ⟨pre, pr, hass, hout, hbound, ?_⟩
  intro hEH v hv
  rw [hEH v hv]
  exact factor_from_short_dlog N d p q hN hd hp hq

/-- ⚠ ANTI-VACUITY — **THE RSA SETTING IS INHABITED AND THE FACTOR IS PROPER.**  At
`N = 15 = 3·5`, `d = 6`: the conclusion's `p ∣ N ∧ 1 < p ∧ p < N` is a real statement about a real
factorisation, not an empty one. -/
theorem the_factoring_conclusion_is_inhabited :
    (15 : Nat) = 3 * 5 ∧ (6 : Nat) = 3 + 5 - 2 ∧ 2 ≤ 3 ∧ 2 ≤ 5
      ∧ (3 ∣ 15 ∧ 1 < 3 ∧ 3 < 15 ∧ 3 * (6 - 3 + 2) = 15) := by
  refine ⟨rfl, rfl, by omega, by omega, ⟨5, rfl⟩, by omega, by omega, by omega⟩

end FormalRV.Audit.ShorSucceedsWithBoundedProbability
