import FormalRV.QParamSpecPPM.CompilationClauses.OutcomeBudget

/-!
# The eight compilation obligations, including source outcomes and probability error

This extends the existing quantum-only checker without changing its clients. The source-spec
demand consumes the already proved source state and outcome columns. The frame demand checks
that retained wires include all outcome records. The error-budget demand checks both written
budgets. The remaining obligations reuse the verified compiler directly.

Consequently a proof of this checker derives the actual compiled state and outcome claims.
Resource accounting and classical support clauses remain separate from these two columns.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SemanticCompilation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.ApproximateSpec FormalRV.QParamSpecPPM.ApproximateOutcomes
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.OutcomeTransfer
open scoped Matrix.Norms.L2Operator

/-- The same visible demands now include both the quantum and outcome specifications. -/
noncomputable def meaning {dim : Nat} (w : Witness dim) (e : Option SExpr)
    (k : CompilationChecks.Check) : Prop :=
  CheckedCompilation.meaning w k ∧ match k with
    | .sourceSpec => specOutcomesOf w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel
    | .localFrame => rows w (fun c _ _ ↦
        OutcomeBudget.retains w.defs w.specFuel c w.data w.targetSpec.outcomes)
    | .errorBudget => rows w (fun c pre _ ↦
        budgetWellFormed w.defs w.specFuel c e ∧
        factor w.defs w.specFuel c dim w.targetSpec.outcomes * w.error c *
          ‖inputDensity w.defs w.specFuel c dim pre‖ ≤ budgetValue w.defs w.specFuel c e)
    | _ => True

noncomputable def Verified {dim : Nat} (w : Witness dim) (e : Option SExpr)
    (checks : List CompilationChecks.Check) : Prop := CompilationChecks.Satisfies (meaning w e) checks

theorem Verified.get {dim : Nat} {w : Witness dim} {e : Option SExpr} {checks}
    (h : Verified w e checks) (k : CompilationChecks.Check) : meaning w e k :=
  CompilationChecks.Satisfies.get h k

theorem Verified.quantum {dim : Nat} {w : Witness dim} {e : Option SExpr} {checks}
    (h : Verified w e checks) : CheckedCompilation.Verified w checks := by
  exact ⟨h.1, fun k hk ↦ (h.2 k hk).1⟩

theorem Verified.outcome_conditions {dim : Nat} {w : Witness dim} {e : Option SExpr} {checks}
    (h : Verified w e checks) : OutcomeTransfer.conditions w e := by
  exact OutcomeBudget.conditions_of_retained h.quantum e
    (rows_and (h.get .localFrame).2 (h.get .errorBudget).2)

/-- Both target columns follow from the source spec and local compiler obligations. -/
theorem Verified.sound {dim : Nat} {w : Witness dim} {e : Option SExpr} {checks}
    (h : Verified w e checks) :
    ∃ actual : BaseCom dim,
      FormalRV.QParamPPM.Synthesis.denote w.policy w.rawGadgets w.targetFuel w.arrays dim
        w.ancBase w.recordBase w.measurementAnc w.env w.target = some actual ∧
      approxSpecTriple w.targetSpec w.defs w.specFuel w.context dim actual ∧
      approxSpecOutcomesOf w.targetSpec e w.defs w.specFuel w.context dim actual :=
  semantic_spec_of_verified h.quantum e (h.get .sourceSpec).2 h.outcome_conditions

/-- Source semantic proofs can be supplied after the compiler evidence has been established. -/
theorem verified_of_source {dim : Nat} {w : Witness dim} {e : Option SExpr} {checks}
    (hcomplete : CompilationChecks.complete checks = true)
    (hcompiler : ∀ k ∈ checks, k ≠ .sourceSpec → meaning w e k)
    (hstate : specTriple w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel)
    (houtcomes : specOutcomesOf w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel) :
    Verified w e checks := by
  refine ⟨hcomplete, ?_⟩
  intro k hk
  by_cases hs : k = .sourceSpec
  · subst k
    exact ⟨hstate, houtcomes⟩
  · exact hcompiler k hk hs

#verify_clean FormalRV.QParamSpecPPM.SemanticCompilation.Verified.sound
#verify_clean FormalRV.QParamSpecPPM.SemanticCompilation.verified_of_source

end FormalRV.QParamSpecPPM.SemanticCompilation
