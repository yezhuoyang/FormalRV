import FormalRV.QParamSpecPPM.Semantics.ApproximateSource
import FormalRV.QParamSpec.QParam.QParamEval

/-!
# Error-bound transformation of parsed specifications

This module transforms parsed specifications for local compilation certificates: `combine`, `assertion`
and `block` add the compiler budget and the continuity-scaled source error, and `sameClauses`,
`declaration_preserved`, `error_value`, `wellFormed` and `assertion_of_source` prove the transformation
sound; `TotalErrorMatches` relates a target to its source. The supplied compiler budget is an
obligation, not a theorem inferred from a sum of synthesis requests, and an absent compiler bound denotes
zero (`compilerOption`). Source approximation is scaled by the explicitly supplied continuity bound for
the same resource map used by the local compilation certificate; `under_budget_rejected` shows that an
under-budgeted handwritten replacement cannot discharge the emitted recurrence.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SpecErrorEmission

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open ApproximateSpec
open scoped Matrix.Norms.L2Operator

/-- The target budget is `compiler + continuity * source`; absent bounds mean exact zero. -/
def combine (compiler : Option SExpr) (continuity : SExpr) (source : Option SExpr) :
    Option SExpr :=
  match compiler, source with
  | none, none => none
  | some e, none => some e
  | none, some e => some (.mul continuity e)
  | some e, some s => some (.add e (.mul continuity s))

/-- A literal zero compiler budget uses the language's existing exact convention. -/
def compilerOption (e : SExpr) : Option SExpr :=
  match e with
  | .lit 0 => none
  | e => some e

def assertion (compiler : Option SExpr) (continuity : SExpr) (source : Assertion) :
    Assertion :=
  { source with err := combine compiler continuity source.err }

/-- Only the approximation field changes. In particular, classical conjuncts and the entire
outcome conjunction retain their source meaning; their correctness is a separate proof column. -/
def block (compiler : Option SExpr) (continuity : SExpr) (source : SpecBlock) : SpecBlock :=
  { source with ensures := source.ensures.map (assertion compiler continuity) }

theorem sameClauses (compiler : Option SExpr) (continuity : SExpr) (source : SpecBlock) :
    SameClauses source (block compiler continuity source) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl⟩ <;>
    cases he : source.ensures <;> simp [block, assertion, he]

theorem declaration_preserved (compiler : Option SExpr) (continuity : SExpr)
    (source : SpecBlock) :
    (block compiler continuity source).unit = source.unit ∧
    (block compiler continuity source).qWidth = source.qWidth ∧
    (block compiler continuity source).resource = source.resource := ⟨rfl, rfl, rfl⟩

/-- This equality uses the existing complex expression evaluator at the caller's actual fuel.
Reality is explicit; taking real parts must not silently discard a complex cross term. -/
theorem error_value (de : DefEnv) (fuel : Nat) (c : Ctx) (source : Assertion)
    (compiler : Option SExpr) (continuity : SExpr)
    (hreal : (SExpr.evalF de fuel c continuity).im = 0) :
    errorValue de fuel c (assertion compiler continuity source) =
      errorValue de fuel c { source with err := compiler } +
        (SExpr.evalF de fuel c continuity).re * errorValue de fuel c source := by
  cases compiler <;> cases he : source.err <;>
    simp [assertion, combine, errorValue, he, evalF_add_any, evalF_mul_any,
      Complex.mul_re, hreal]

/-- The synthesis resource column continues to bound compilation alone. This additive binding
relates that column to the total target assertion, including any inherited source error. The
legacy `BoundContract.ErrorBoundMatches` equality is left unchanged for exact-source clients. -/
def TotalErrorMatches (source : Assertion) (compiler continuity : SExpr)
    (target : Assertion) : Prop :=
  target.err = combine (compilerOption compiler) continuity source.err

theorem compiler_value (de : DefEnv) (fuel : Nat) (c : Ctx) (source : Assertion)
    (compiler : SExpr) :
    errorValue de fuel c { source with err := compilerOption compiler } =
      (SExpr.evalF de fuel c compiler).re := by
  cases compiler with
  | lit n => cases n <;> simp [compilerOption, errorValue, evalF_lit_any]
  | _ => rfl

theorem TotalErrorMatches.value {source target : Assertion} {compiler continuity : SExpr}
    (h : TotalErrorMatches source compiler continuity target)
    (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hreal : (SExpr.evalF de fuel c continuity).im = 0) :
    errorValue de fuel c target = (SExpr.evalF de fuel c compiler).re +
      (SExpr.evalF de fuel c continuity).re * errorValue de fuel c source := by
  have he : errorValue de fuel c target =
      errorValue de fuel c (assertion (compilerOption compiler) continuity source) := by
    unfold errorValue
    exact congrArg (fun e : Option SExpr =>
      match e with | none => 0 | some e => (SExpr.evalF de fuel c e).re) h
  rw [he, error_value de fuel c source (compilerOption compiler) continuity hreal,
    compiler_value]

/-- Input presence, real values and nonnegativity are inherited compositionally. No unknown
function, missing array, imaginary budget or negative budget becomes valid by this transform. -/
theorem wellFormed (de : DefEnv) (fuel : Nat) (c : Ctx) (source : Assertion)
    (compiler : Option SExpr) (continuity : SExpr)
    (hs : errorWellFormed de fuel c source)
    (hc : errorWellFormed de fuel c { source with err := compiler })
    (hL : errorWellFormed de fuel c { source with err := some continuity }) :
    errorWellFormed de fuel c (assertion compiler continuity source) := by
  rcases hL with ⟨hLa, ⟨hLi, hLr⟩, hLn⟩
  change (∀ name ∈ errorArrayNames continuity, ∃ values, (name, values) ∈ c.arrs) at hLa
  change ErrorInputs.Supplied c continuity at hLi
  change (SExpr.evalF de fuel c continuity).im = 0 at hLr
  change 0 ≤ (SExpr.evalF de fuel c continuity).re at hLn
  cases compiler <;> cases he : source.err <;>
    simp only [assertion, combine, he, errorWellFormed, errorArraysBound,
      errorInputsSupplied, errorValue, errorArrayNames, List.mem_append,
      ErrorInputs.supplied_add, ErrorInputs.supplied_mul,
      evalF_add_any, evalF_mul_any, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] at hs hc ⊢
  · exact hs
  · exact ⟨(fun name h => h.elim (hLa name) (hs.1 name)),
      ⟨⟨hLi, hs.2.1.1⟩, by simp [hLr, hs.2.1.2]⟩,
      by simpa [hLr] using! mul_nonneg hLn hs.2.2⟩
  · exact hc
  · exact ⟨(fun name h => h.elim (hc.1 name)
        (fun h => h.elim (hLa name) (hs.1 name))),
      ⟨⟨hc.2.1.1, hLi, hs.2.1.1⟩,
        by simp [hc.2.1.2, hLr, hs.2.1.2]⟩,
      by simpa [hLr] using! add_nonneg hc.2.2 (mul_nonneg hLn hs.2.2)⟩

/-- Reuse the proved source approximation and the existing local compiler theorem. The error
budget obligation is discharged by the emitted expression itself; local lowering, continuity
and preservation by the resource map remain explicit checked premises. -/
theorem assertion_of_source (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (source : Assertion) (compiler : Option SExpr) (continuity : SExpr)
    (ρin ρs ρp : DensityMat dim) (J : DensityMat dim → DensityMat dim)
    (hs : approxAssertionHolds de fuel c dim source ρin ρs)
    (hc : errorWellFormed de fuel c { source with err := compiler })
    (hL : errorWellFormed de fuel c { source with err := some continuity })
    (hlower : ‖ρp - J ρs‖ ≤
      errorValue de fuel c { source with err := compiler } * ‖ρin‖)
    (hlip : ∀ σ τ, ‖J σ - J τ‖ ≤
      (SExpr.evalF de fuel c continuity).re * ‖σ - τ‖)
    (hpost : ∀ σ, assertionHolds de fuel c dim source σ →
      assertionHolds de fuel c dim source (J σ)) :
    approxAssertionHolds de fuel c dim (assertion compiler continuity source) ρin ρp := by
  apply ApproximateSource.assertion_of_source de fuel c dim source
    (assertion compiler continuity source) rfl ρin ρs ρp J
    (errorValue de fuel c { source with err := compiler })
    (SExpr.evalF de fuel c continuity).re hs
    (wellFormed de fuel c source compiler continuity hs.1 hc hL) hlower hL.2.2 hlip hpost
  exact le_of_eq (error_value de fuel c source compiler continuity hL.2.1.2).symm

/-- An under-budgeted handwritten replacement cannot discharge the emitted recurrence. -/
theorem under_budget_rejected (ε L source target : ℝ)
    (h : target < ε + L * source) : ¬ ε + L * source ≤ target := not_le.mpr h

#verify_clean sameClauses
#verify_clean declaration_preserved
#verify_clean error_value
#verify_clean compiler_value
#verify_clean TotalErrorMatches.value
#verify_clean wellFormed
#verify_clean assertion_of_source
#verify_clean under_budget_rejected

-- Exact and already-approximate sources use the same transformation.
example (source : Assertion) (h : source.err = none) :
    (assertion none (.lit 1) source).err = none := by simp [assertion, combine, h]
example (source : Assertion) (h : source.err = some (.lit 2)) :
    (assertion (some (.lit 1)) (.lit 3) source).err =
      some (.add (.lit 1) (.mul (.lit 3) (.lit 2))) := by simp [assertion, combine, h]
example : ¬ (1 : ℝ) + 3 * 2 ≤ 6 := under_budget_rejected 1 3 2 6 (by norm_num)

end FormalRV.QParamSpecPPM.SpecErrorEmission
