import FormalRV.QParamSpecPPM.CompilationClauses.SemanticCompilation
import FormalRV.QParamSpecPPM.CompilationClauses.ClassicalTransfer

/-!
# Source-to-target semantic specifications including classical equations

This is the complete semantic interpretation of the eight visible compilation demands:
quantum state, classical equations in `ensures`, and outcome probabilities. Source proofs are
reused; resource locality and inductive compiler certificates supply the target proof. Resource
cost accounting is a separate specification column and is not claimed by this theorem.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SemanticCompilationWithRecords

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.ClassicalTransfer
open FormalRV.QParamSpecPPM.ApproximateOutcomes

noncomputable def meaning {dim : Nat} (w : Witness dim) (e : Option SExpr)
    (k : CompilationChecks.Check) : Prop :=
  SemanticCompilation.meaning w e k ∧ match k with
    | .sourceSpec => specCregOf w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel
    | .localFrame => rows w (fun c _ post => resourceLocal w.defs w.specFuel c dim post (w.junk c))
    | _ => True

noncomputable def Verified {dim : Nat} (w : Witness dim) (e : Option SExpr)
    (checks : List CompilationChecks.Check) : Prop := CompilationChecks.Satisfies (meaning w e) checks

theorem Verified.get {dim : Nat} {w : Witness dim} {e : Option SExpr} {checks}
    (h : Verified w e checks) (k : CompilationChecks.Check) : meaning w e k :=
  CompilationChecks.Satisfies.get h k

theorem Verified.stateAndOutcomes {dim : Nat} {w : Witness dim} {e : Option SExpr} {checks}
    (h : Verified w e checks) : SemanticCompilation.Verified w e checks :=
  ⟨h.1, fun k hk => (h.2 k hk).1⟩

/-- The full `ensures` assertion uses one comparison state for quantum and classical claims.
The actual outcome probabilities obey the separate explicitly written probability tolerance. -/
theorem Verified.sound {dim : Nat} {w : Witness dim} {e : Option SExpr} {checks}
    (h : Verified w e checks) :
    ∃ actual : BaseCom dim,
      FormalRV.QParamPPM.Synthesis.denote w.policy w.rawGadgets w.targetFuel w.arrays dim
        w.ancBase w.recordBase w.measurementAnc w.env w.target = some actual ∧
      approxFullTriple w.targetSpec w.defs w.specFuel w.context dim actual ∧
      approxSpecOutcomesOf w.targetSpec e w.defs w.specFuel w.context dim actual := by
  have hv := h.stateAndOutcomes
  obtain ⟨_, hg, _, ht⟩ := hv.quantum.get .executionPins
  obtain ⟨actual, hd, he⟩ := ht.denote hg
  exact ⟨actual, hd, full_of_verified hv.quantum (h.get .sourceSpec).2
    (h.get .localFrame).2 actual he,
    OutcomeTransfer.outcomes_of_verified hv.quantum e (hv.get .sourceSpec).2
      hv.outcome_conditions actual he⟩

/-- Reuse the source's classical proof after its state/outcome compilation checks are proved. -/
theorem verified_of_source {dim : Nat} {w : Witness dim} {e : Option SExpr} {checks}
    (hv : SemanticCompilation.Verified w e checks)
    (hsource : specCregOf w.sourceSpec w.defs w.specFuel w.context dim w.sourceModel)
    (hlocal : rows w (fun c _ post => resourceLocal w.defs w.specFuel c dim post (w.junk c))) :
    Verified w e checks := by
  refine ⟨hv.1, ?_⟩
  intro k hk
  refine ⟨hv.2 k hk, ?_⟩
  cases k with
  | sourceSpec => exact hsource
  | localFrame => exact hlocal
  | parameterBindings | executionPins | localCompilation | cleanResources | errorBudget |
      preservedClauses => trivial

#verify_clean FormalRV.QParamSpecPPM.SemanticCompilationWithRecords.Verified.sound
#verify_clean FormalRV.QParamSpecPPM.SemanticCompilationWithRecords.verified_of_source

end FormalRV.QParamSpecPPM.SemanticCompilationWithRecords
