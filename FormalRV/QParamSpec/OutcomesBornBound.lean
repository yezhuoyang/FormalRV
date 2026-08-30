/-
  FormalRV.QParamSpec.OutcomesBornBound —
  ★★★★★★ **A PARSED `outcomes` ROW *IS* A BORN BOUND ON THE LOWERED PROGRAM.**

  ## §0 WHY THIS EXISTS — the convention it enforces

  A paper's final semantic theorem must READ the spec parsed from its `.prog` and **use** it.
  Reading is not enough: a theorem may take `specOutcomesOf b …` as a hypothesis and then merely
  restate it, in which case it holds for ANY artifact — including one that computes nothing.  That
  is the failure this module exists to prevent.

  `specOutcomesOf b de fuel c dim C` is, by definition, `underBinders` wrapped around

      match b.assumes with
      | some pre => outcomesHolds de fuel c' dim (c_eval C ρ₀) b.outcomes
      | none     => b.outcomes = Outcomes.none

  so when the block's `outcomes` is a `Pr[ pr ] ≥ bound` line it unfolds to a genuine inequality on
  the BORN PROBABILITY of the artifact's own predicate `pr`, over the state the artifact's own
  `assumes` line denotes, evolved by the LOWERED program `C`.  Consuming a row means passing
  through this lemma; a theorem that does not cannot be depending on the artifact.

  ⚠ Nothing here proves any row.  This is the *reading*, made usable.

  ## §1 THE TWO BINDER SHAPES

  Program blocks in this corpus come with either no `∀` prefix (`Gidney2025`'s `gidney2025`) or a
  single one (`50_Shor.prog`'s `spec shor: ∀ r < N .`), so both are supplied:

    * `specOutcomesOf_born_bound_nil` — `b.binders = []`;
    * `specOutcomesOf_born_bound_one` — `b.binders = [(v, some bd)]`, giving the bound at every
      admissible instantiation of the binder.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.QParamMeaning

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix

/-- The output state a block's own `assumes` line denotes, evolved by the lowered program. -/
noncomputable def rowOutputState {dim : Nat} (de : DefEnv) (fuel : Nat) (c : Ctx)
    (C : BaseCom dim) (pre : Assertion) : DensityMat dim :=
  c_eval C (Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ)

/-- ★★★★★★ **A `∀`-FREE `outcomes` ROW IS A BORN BOUND.**

For a block with no binder prefix, `specOutcomesOf` unfolds to

    (bound) ≤ (eventProb … (rowOutputState …) pr).re

— the Born probability of the block's OWN `outcomes` predicate over the LOWERED program's output.
Every hypothesis but `hrow` is a `rfl` fact about the parse. -/
theorem specOutcomesOf_born_bound_nil (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : b.binders = []) (hass : b.assumes = some pre)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hrow : specOutcomesOf b de fuel c dim C) :
    (SExpr.evalF de fuel c bound).re
      ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re := by
  simp only [specOutcomesOf, hbind, underBinders, hass, specOutcomes, hout,
    outcomesHolds, CmpOp.relR, rowOutputState] at hrow ⊢
  exact hrow

/-- ★★★★★★ **A ONE-BINDER `outcomes` ROW IS A BORN BOUND AT EVERY ADMISSIBLE INSTANTIATION.**

`50_Shor.prog`'s `spec shor: ∀ r < N .` is this shape.  The conclusion is the same Born inequality,
now at the ctx the binder extends — so the artifact's own quantifier is respected rather than
dropped. -/
theorem specOutcomesOf_born_bound_one (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr) (v : String) (bd : SExpr)
    (hbind : b.binders = [(v, some bd)]) (hass : b.assumes = some pre)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hrow : specOutcomesOf b de fuel c dim C) :
    ∀ j : Nat, j < toN (SExpr.evalF de fuel c bd) →
      (SExpr.evalF de fuel (c.withVar v ((j : Nat) : ℂ)) bound).re
        ≤ (eventProb de fuel (c.withVar v ((j : Nat) : ℂ)) dim
            (rowOutputState de fuel (c.withVar v ((j : Nat) : ℂ)) C pre) pr).re := by
  simp only [specOutcomesOf, hbind, underBinders, hass, specOutcomes, hout,
    outcomesHolds, CmpOp.relR, rowOutputState] at hrow ⊢
  exact hrow

/-! ## §2 CONTROLS -/

/-- **CONTROL — THE UNFOLDING IS NOT AN IDENTITY.**  A block whose `outcomes` is `Outcomes.none`
carries NO Born bound: `outcomesHolds` on it is `True`, so no inequality can be extracted.  This is
why the `hout` hypothesis (the row really is a `Pr[…] ≥ …`) is load-bearing rather than cosmetic —
without it the lemma would be claiming a bound from a block that states none. -/
theorem none_outcomes_carries_no_bound (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) :
    outcomesHolds de fuel c dim ρ Outcomes.none := trivial

end FormalRV.QParamSpec.QParamSpec.Meaning
