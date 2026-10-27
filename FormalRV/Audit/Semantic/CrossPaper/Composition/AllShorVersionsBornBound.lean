import FormalRV.QParamSpec.OutcomesBornBound
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.Audit.Textbook.Semantic.Composition.Proof

/-!
# Every Shor version's top row is a Born bound on its lowered program

This module applies `QParamSpec.OutcomesBornBound` to the top-level block of each version of Shor in the
repository, so that each final semantic theorem consumes the spec parsed from its own `.prog`. For each
version it pins the parse shape (`gidney2025_parse_shape`, `ge2021_parse_shape`,
`cainxu2026_parse_shape`) and proves that the row implies a Born bound
(`gidney2025_row_is_a_born_bound`, `ge2021_row_is_a_born_bound`, `cainxu2026_row_is_a_born_bound`,
`vanillaShor_row_is_a_born_bound`). A drifting `.prog` breaks a `rfl` here rather than silently
weakening a capstone.

## The rule

A paper's final semantic theorem must read the spec parsed from its own `.prog` and consume it. Reading
alone is not enough: a theorem that takes `specOutcomesOf b …` and merely restates it holds for any
artifact, including one that computes nothing
(`Gidney2025.FullSemanticCorrectness.conjunct2_needs_no_prog_control` is that defect, compiled).
Consuming means passing through `QParamSpec.OutcomesBornBound`, which turns a parsed `Pr[ pr ] ≥ bound`
row into an inequality on the Born probability of the artifact's own predicate, over the state its own
`assumes` denotes, evolved by the lowered program:
`(evalF … bound).re ≤ (eventProb … (c_eval C ρ₀) pr).re`.

## The four blocks

| version | `.prog` | parsed block | `∀` prefix |
|---------|---------|--------------|------------|
| vanilla Shor | `Shor.prog` | `shShorReq` (`"shor"`) | `∀ r < N` |
| Gidney–Ekerå 2021 | `GE2021.prog` | `geTopReq` (`"ge2021Ideal"`) | none |
| Gidney 2025 | `Gidney2025.prog` | `gTopReq` (`"gidney2025"`) | none |
| Cain–Xu 2026 | `CainXu2026.prog` | `cxTopReq` (`"cainxu2026"`) | none |

The vanilla block's `∀ r < N` is not dropped: it goes through the one-binder form, and the block's
`requires` guards it, so the bound is delivered at every `r` the `requires` admits.

## Scope

This module proves no row. Each theorem is `row → Born bound`; the rows themselves are separate
obligations. What it establishes is that closing a row yields a statement about the lowered program's
measured distribution, not merely about a Lean-side lookalike.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.AllShorVersionsBornBound

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix

/-! ## §2 GIDNEY 2025 — `Gidney2025.prog`, block `gidney2025` -/

open FormalRV.Audit.Gidney2025.ResourceProof (gTopReq) in
/-- The parse shape of Gidney 2025's top-level block: no `∀`, an `assumes`, and a `Pr[…] ≥ …`. -/
theorem gidney2025_parse_shape :
    ∃ (pre : Assertion) (pr : SProp') (bound : SExpr),
      gTopReq.binders = [] ∧ gTopReq.assumes = some pre
      ∧ gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound :=
  ⟨_, _, _, rfl, rfl, rfl⟩

open FormalRV.Audit.Gidney2025.ResourceProof (gTopReq) in
/-- **GIDNEY 2025's ROW IS A BORN BOUND ON ITS LOWERED PROGRAM.** -/
theorem gidney2025_row_is_a_born_bound
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : gTopReq.binders = []) (hass : gTopReq.assumes = some pre)
    (hout : gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hrow : specOutcomesOf gTopReq de fuel c dim C) :
    (SExpr.evalF de fuel c bound).re
      ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re :=
  specOutcomesOf_born_bound_nil gTopReq de fuel c dim C pre pr bound hbind hass hout
    trivial hrow

/-! ## §3 Gidney–ekerÅ 2021 — `GE2021.prog`, block `ge2021Ideal` -/

open FormalRV.Audit.GidneyEkera2021.ResourceProof (geTopReq) in
theorem ge2021_parse_shape :
    ∃ (pre : Assertion) (pr : SProp') (bound : SExpr),
      geTopReq.binders = [] ∧ geTopReq.assumes = some pre
      ∧ geTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound :=
  ⟨_, _, _, rfl, rfl, rfl⟩

open FormalRV.Audit.GidneyEkera2021.ResourceProof (geTopReq) in
/-- **GIDNEY–EKERÅ 2021's ROW IS A BORN BOUND ON ITS LOWERED PROGRAM.** -/
theorem ge2021_row_is_a_born_bound
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : geTopReq.binders = []) (hass : geTopReq.assumes = some pre)
    (hout : geTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hrow : specOutcomesOf geTopReq de fuel c dim C) :
    (SExpr.evalF de fuel c bound).re
      ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re :=
  specOutcomesOf_born_bound_nil geTopReq de fuel c dim C pre pr bound hbind hass hout
    trivial hrow

/-! ## §4 CAIN–XU 2026 — `CainXu2026.prog`, block `cainxu2026` -/

open FormalRV.Audit.CainXu2026.ProgramProof (cxTopReq) in
theorem cainxu2026_parse_shape :
    ∃ (pre : Assertion) (pr : SProp') (bound : SExpr),
      cxTopReq.binders = [] ∧ cxTopReq.assumes = some pre
      ∧ cxTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound :=
  ⟨_, _, _, rfl, rfl, rfl⟩

open FormalRV.Audit.CainXu2026.ProgramProof (cxTopReq) in
/-- **CAIN–XU 2026's ROW IS A BORN BOUND ON ITS LOWERED PROGRAM.** -/
theorem cainxu2026_row_is_a_born_bound
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : cxTopReq.binders = []) (hass : cxTopReq.assumes = some pre)
    (hout : cxTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hrow : specOutcomesOf cxTopReq de fuel c dim C) :
    (SExpr.evalF de fuel c bound).re
      ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re :=
  specOutcomesOf_born_bound_nil cxTopReq de fuel c dim C pre pr bound hbind hass hout
    trivial hrow

/-! ## §5 VANILLA SHOR — `Shor.prog`, block `shor` (the `∀ r < N` one) -/

open FormalRV.QParamSpec.CorpusShor (shShorReq) in
/-- **VANILLA SHOR'S ROW IS A BORN BOUND AT EVERY `r` THE BLOCK'S OWN `requires` ADMITS.**
Its block carries the artifact's `∀ r < N`, so the one-binder form is used and the quantifier is
respected rather than dropped — and since 2026-08-31 the block's `requires` GUARDS it, so "every
admissible `r`" means every `r` satisfying `BasicSetting`, not every `r < N`. -/
theorem vanillaShor_row_is_a_born_bound
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr) (v : String) (bd : SExpr)
    (hbind : shShorReq.binders = [(v, some bd)]) (hass : shShorReq.assumes = some pre)
    (hout : shShorReq.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    -- THE GUARD (2026-08-31).  `shShorReq.requires` is `BasicSetting(a,r,N,m,bits) → …`,
    -- so `SProp'.guard` is that ANTECEDENT: the bound is claimed only at a `j` that really IS the
    -- order of `a` mod `N`.  WITHOUT THIS the row demanded the bound at EVERY `j < N`, including
    -- values `ofPost` never returns, where the probability is `0` against a positive bound — i.e.
    -- the old statement was FALSE, not merely strong.  See `specOutcomesOf`.
    (hg : ∀ j : Nat, j < toN (SExpr.evalF de fuel c bd) →
      SProp'.holds de fuel (c.withVar v ((j : Nat) : ℂ)) shShorReq.requires.guard)
    (hrow : specOutcomesOf shShorReq de fuel c dim C) :
    ∀ j : Nat, j < toN (SExpr.evalF de fuel c bd) →
      (SExpr.evalF de fuel (c.withVar v ((j : Nat) : ℂ)) bound).re
        ≤ (eventProb de fuel (c.withVar v ((j : Nat) : ℂ)) dim
            (rowOutputState de fuel (c.withVar v ((j : Nat) : ℂ)) C pre) pr).re :=
  specOutcomesOf_born_bound_one shShorReq de fuel c dim C pre pr bound v bd
    hbind hass hout hg hrow

end FormalRV.Audit.AllShorVersionsBornBound
