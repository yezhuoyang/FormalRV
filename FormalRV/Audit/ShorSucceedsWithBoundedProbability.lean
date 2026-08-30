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

  ⚠ WHAT IS STILL OPEN.  `hprog` — the artifact's `outcomes` row — is a HYPOTHESIS here, as it is
  in `AllShorVersionsBornBound`.  Discharging it is the quantum analysis, and for Gidney 2025
  `FullSemanticCorrectness.PaperAssumptionLedger` names what the paper itself assumes to get there.
  These theorems say exactly: IF the artifact meets its own `outcomes` row, THEN the success
  probability is at least the stated number, for the event the artifact itself names.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.AllShorVersionsBornBound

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

The number `1/8` is now IN the statement.  `hprog` is the artifact's own `outcomes` row; everything
else is `rfl` off the parse. -/

/-- ★★★★★★★★ **GIDNEY 2025 SUCCEEDS WITH PROBABILITY AT LEAST `1/8`.**

Given the artifact's `outcomes` row, the LOWERED program's output state assigns Born probability at
least `1/8` to the event `70_Gidney2025.prog` itself names — the Ekerå–Håstad good pair with
nonzero first word. -/
theorem gidney2025_succeeds_with_probability_at_least_one_eighth
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hprog : specOutcomesOf gTopReq de fuel c dim C) :
    ∃ (pre : Assertion) (pr : SProp'),
      gTopReq.assumes = some pre
      ∧ gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have h := specOutcomesOf_born_bound_nil gTopReq de fuel c dim C _ _ _ rfl rfl rfl hprog
  rwa [evalF_one_eighth] at h

/-- ★★★★★★★★ **GIDNEY–EKERÅ 2021 SUCCEEDS WITH PROBABILITY AT LEAST `1/8`.** -/
theorem ge2021_succeeds_with_probability_at_least_one_eighth
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hprog : specOutcomesOf geTopReq de fuel c dim C) :
    ∃ (pre : Assertion) (pr : SProp'),
      geTopReq.assumes = some pre
      ∧ geTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have h := specOutcomesOf_born_bound_nil geTopReq de fuel c dim C _ _ _ rfl rfl rfl hprog
  rwa [evalF_one_eighth] at h

/-- ★★★★★★★★ **CAIN–XU 2026 SUCCEEDS WITH PROBABILITY AT LEAST `1/8`.** -/
theorem cainxu2026_succeeds_with_probability_at_least_one_eighth
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hprog : specOutcomesOf cxTopReq de fuel c dim C) :
    ∃ (pre : Assertion) (pr : SProp'),
      cxTopReq.assumes = some pre
      ∧ cxTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have h := specOutcomesOf_born_bound_nil cxTopReq de fuel c dim C _ _ _ rfl rfl rfl hprog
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

end FormalRV.Audit.ShorSucceedsWithBoundedProbability
