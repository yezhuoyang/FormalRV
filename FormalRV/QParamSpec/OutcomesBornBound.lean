import FormalRV.QParamSpec.QParam.QParamMeaning

/-!
# Parsed `outcomes` rows as Born bounds

This module shows that a parsed `outcomes` row of a spec block is a genuine bound on the Born probability
of the lowered program, so that a theorem using it cannot hold for an artifact that computes nothing.
`specOutcomesOf_born_bound_nil` and `specOutcomesOf_born_bound_one` unfold the row to the inequality on
the output state `rowOutputState`, and `none_outcomes_carries_no_bound` shows that an empty row carries
no bound. The rules for the `Pr[P] ≥ β` shape (`specOutcomes_prPred_of_goodMass`,
`specOutcomesOf_nil_of_goodMass`) derive the row from the mass of good outcomes.

## The convention this enforces

A paper's final semantic theorem must read the spec parsed from its `.prog` and use it. A theorem
that takes `specOutcomesOf b …` as a hypothesis and merely restates it holds for any artifact, so
consuming a row means passing through these lemmas. `specOutcomesOf b de fuel c dim C` is
`underBinders` around: under the block's `requires` guard, if `b.assumes = some pre` then
`outcomesHolds` of `b.outcomes` at `c_eval C` applied to the state `pre` denotes, and otherwise
`b.outcomes = Outcomes.none`. When `outcomes` is a `Pr[pr] ≥ bound` line this is an inequality on
the Born probability of the artifact's own predicate `pr` over its own `assumes` state, evolved by
the lowered program `C`. No paper's row is proved here.

## Binder shapes

Spec blocks come with no `∀` prefix (`spec gidney2025` in `Gidney2025.prog`) or a single one
(`spec shor: ∀ r < N .` in `Shor.prog`): `specOutcomesOf_born_bound_nil` covers `b.binders = []`,
and `specOutcomesOf_born_bound_one` covers `b.binders = [(v, some bd)]`, giving the bound at every
admissible instantiation of the binder.
-/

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

/-- **A `∀`-FREE `outcomes` ROW IS A BORN BOUND.**

For a block with no binder prefix, `specOutcomesOf` unfolds to

    (bound) ≤ (eventProb … (rowOutputState …) pr).re

— the Born probability of the block's OWN `outcomes` predicate over the LOWERED program's output.
Every hypothesis but `hrow` is a `rfl` fact about the parse. -/
theorem specOutcomesOf_born_bound_nil (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : b.binders = []) (hass : b.assumes = some pre)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    -- THE GUARD the block's own `requires` grants this column (2026-08-31).  A block whose
    --   `requires` is not an implication guards on `tt`, so this is `trivial` for it.
    (hg : SProp'.holds de fuel c b.requires.guard)
    (hrow : specOutcomesOf b de fuel c dim C) :
    (SExpr.evalF de fuel c bound).re
      ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re := by
  simp only [specOutcomesOf, hbind, underBinders, hass, specOutcomes, hout,
    outcomesHolds, CmpOp.relR, rowOutputState] at hrow ⊢
  exact hrow hg

/-- **A ONE-BINDER `outcomes` ROW IS A BORN BOUND AT EVERY ADMISSIBLE INSTANTIATION.**

`Shor.prog`'s `spec shor: ∀ r < N .` is this shape.  The conclusion is the same Born inequality,
now at the ctx the binder extends — so the artifact's own quantifier is respected rather than
dropped. -/
theorem specOutcomesOf_born_bound_one (b : SpecBlock)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr) (v : String) (bd : SExpr)
    (hbind : b.binders = [(v, some bd)]) (hass : b.assumes = some pre)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    -- AT EACH INSTANTIATION.  For `Shor.prog` this is `BasicSetting(a, j, N, m, bits)` —
    --    i.e. the bound is claimed only at a `j` that really is the order, which is the whole
    --    content of the 2026-08-31 guard.  The unguarded reading was FALSE; see `specOutcomesOf`.
    (hg : ∀ j : Nat, j < toN (SExpr.evalF de fuel c bd) →
      SProp'.holds de fuel (c.withVar v ((j : Nat) : ℂ)) b.requires.guard)
    (hrow : specOutcomesOf b de fuel c dim C) :
    ∀ j : Nat, j < toN (SExpr.evalF de fuel c bd) →
      (SExpr.evalF de fuel (c.withVar v ((j : Nat) : ℂ)) bound).re
        ≤ (eventProb de fuel (c.withVar v ((j : Nat) : ℂ)) dim
            (rowOutputState de fuel (c.withVar v ((j : Nat) : ℂ)) C pre) pr).re := by
  simp only [specOutcomesOf, hbind, underBinders, hass, specOutcomes, hout,
    outcomesHolds, CmpOp.relR, rowOutputState] at hrow ⊢
  intro j hj
  exact hrow j hj (hg j hj)

/-! ## §2 Controls -/

/-- **CONTROL — THE UNFOLDING IS NOT AN IDENTITY.**  A block whose `outcomes` is `Outcomes.none`
carries NO Born bound: `outcomesHolds` on it is `True`, so no inequality can be extracted.  This is
why the `hout` hypothesis (the row really is a `Pr[…] ≥ …`) is load-bearing rather than cosmetic —
without it the lemma would be claiming a bound from a block that states none. -/
theorem none_outcomes_carries_no_bound (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (ρ : DensityMat dim) :
    outcomesHolds de fuel c dim ρ Outcomes.none := trivial

/-! ## §3  The `≥`-shape rules — moved here 2026-09-04

Written first in `Audit/CainXu2026/Semantic/OutcomesChain.lean`, and moved because they are general
in `b : SpecBlock` and THREE lanes owe the same shape.  This file already carries the `≤` direction
(`specOutcomesOf_born_bound_nil`), so the two directions of the `outcomes` column now sit together.
-/

/-! ## §3  The missing composition rule — the `Pr[P] ≥ β` shape

`Audit/DeterministicOutcomes.lean` supplies the `= 1` shape and says, in its own header, that the
`≥` shape has nothing.  This is the `≥` shape, derived from `eventProb`'s definition and nothing
else: `eventProb` is a sum of Born reads filtered by the predicate, so ANY finite set of record
values the predicate accepts lower-bounds it by its own mass.

`hnn` is a hypothesis and not a theorem **on purpose**: `DensityMat dim` is `abbrev DensityMat :=
Square dim` (Core/DensitySem.lean:30) with no positivity carried, so "a Born read is non-negative"
is not available from the type.  Stating it is the honest price. -/

/-- the Born reads `eventProb` sums, at the width the predicate asks for. -/
noncomputable abbrev eventReads (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (pr : SProp') (rho : DensityMat dim) (v : Nat) : ℝ :=
  (bandReadsProb dim ((List.range (eventWidth de F c pr)).map (fun j => c.recBase + j)) v rho).re

open Classical in
/-- **THE `≥`-SHAPE RULE: A SET OF ACCEPTED RECORD VALUES LOWER-BOUNDS THE EVENT.**

Read as Hoare: this is CONSEQUENCE for the `outcomes` column — the row's bound is weakened to the
mass the chain actually delivers, and everything else is `eventProb`'s definition. -/
theorem specOutcomes_prPred_of_goodMass (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim : Nat) (pr : SProp') (bound : SExpr) (rho : DensityMat dim) (S : Finset Nat)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hSsub : S ⊆ Finset.range (2 ^ eventWidth de F c pr))
    (hgood : ∀ e ∈ S, SProp'.holds de F { c with regs := fun k => Nat.testBit e k } pr)
    (hnn : ∀ v ∈ Finset.range (2 ^ eventWidth de F c pr), 0 ≤ eventReads de F c dim pr rho v)
    (hmass : (SExpr.evalF de F c bound).re ≤ ∑ e ∈ S, eventReads de F c dim pr rho e) :
    specOutcomes b de F c dim rho := by
  classical
  show outcomesHolds de F c dim rho b.outcomes
  rw [hout]
  show (SExpr.evalF de F c bound).re ≤ (eventProb de F c dim rho pr).re
  -- (1) `eventProb` is a `List.sum` over `List.range (2^w)`; its `.re` is the `Finset` sum of the
  --     summands' `.re`, which is where the filtered comparison can happen.
  have hE : (eventProb de F c dim rho pr).re
      = ∑ v ∈ Finset.range (2 ^ eventWidth de F c pr),
          (if SProp'.holds de F { c with regs := fun k => Nat.testBit v k } pr
           then eventReads de F c dim pr rho v else 0) := by
    show (((List.range (2 ^ eventWidth de F c pr)).map (fun v =>
        if SProp'.holds de F { c with regs := fun k => Nat.testBit v k } pr
        then bandReadsProb dim ((List.range (eventWidth de F c pr)).map
              (fun j => c.recBase + j)) v rho else 0)).sum).re = _
    rw [show ((List.range (2 ^ eventWidth de F c pr)).map (fun v =>
        if SProp'.holds de F { c with regs := fun k => Nat.testBit v k } pr
        then bandReadsProb dim ((List.range (eventWidth de F c pr)).map
              (fun j => c.recBase + j)) v rho else 0)).sum
      = ∑ v ∈ Finset.range (2 ^ eventWidth de F c pr),
        (if SProp'.holds de F { c with regs := fun k => Nat.testBit v k } pr
         then bandReadsProb dim ((List.range (eventWidth de F c pr)).map
              (fun j => c.recBase + j)) v rho else 0) from rfl]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hv : SProp'.holds de F { c with regs := fun k => Nat.testBit v k } pr
    · rw [if_pos hv, if_pos hv]
    · rw [if_neg hv, if_neg hv]; simp
  rw [hE]
  refine le_trans hmass ?_
  -- (2) the mass on `S` is at most the filtered sum over the whole range
  have hS : ∑ e ∈ S, eventReads de F c dim pr rho e
      = ∑ e ∈ S, (if SProp'.holds de F { c with regs := fun k => Nat.testBit e k } pr
                  then eventReads de F c dim pr rho e else 0) := by
    refine Finset.sum_congr rfl ?_
    intro e he
    rw [if_pos (hgood e he)]
  rw [hS]
  refine Finset.sum_le_sum_of_subset_of_nonneg hSsub ?_
  intro v hv _
  by_cases hp : SProp'.holds de F { c with regs := fun k => Nat.testBit v k } pr
  · rw [if_pos hp]; exact hnn v hv
  · rw [if_neg hp]

/-! ## §4  The `≥`-shape rule, at the row level

`specOutcomes_prPred_of_goodMass` discharges the column at ONE state; a `∀`-free block's row is that
column at the state its own `assumes` denotes, so the bridge is `underBinders` at `[]`. -/

/-- **THE ROW, FROM THE MASS.**  The `∀`-free companion of §3, in the shape a lane owes. -/
theorem specOutcomesOf_nil_of_goodMass (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx)
    (dim : Nat) (C : BaseCom dim) (pre : Assertion) (pr : SProp') (bound : SExpr) (S : Finset Nat)
    (hbind : b.binders = [])
    (hass : b.assumes = some pre)
    (hout : b.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hSsub : S ⊆ Finset.range (2 ^ eventWidth de F c pr))
    (hgood : ∀ e ∈ S, SProp'.holds de F { c with regs := fun k => Nat.testBit e k } pr)
    (hnn : ∀ v ∈ Finset.range (2 ^ eventWidth de F c pr),
        0 ≤ eventReads de F c dim pr (rowOutputState de F c C pre) v)
    (hmass : (SExpr.evalF de F c bound).re
        ≤ ∑ e ∈ S, eventReads de F c dim pr (rowOutputState de F c C pre) e) :
    specOutcomesOf b de F c dim C := by
  show underBinders de F b.binders c _
  rw [hbind]
  show SProp'.holds de F c b.requires.guard → _
  intro _
  rw [hass]
  exact specOutcomes_prPred_of_goodMass b de F c dim pr bound
    (rowOutputState de F c C pre) S hout hSsub hgood hnn hmass


end FormalRV.QParamSpec.QParamSpec.Meaning
