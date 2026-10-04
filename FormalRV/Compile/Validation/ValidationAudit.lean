import FormalRV.Compile.Validation.ValidationTraversal
import FormalRV.Compile.Validation.ValidatedSurgery

/-!
Every measurement returned by the executable traversal carries Lean proofs of local validation
and source correspondence. These proofs feed the density-matrix theorem directly. This does not
assert a whole-program simulation theorem for the traversal's classical store or call bindings.
-/

namespace FormalRV.Compile.ValidationTraversal

open FormalRV.Compile.TranslationValidation
open FormalRV.QParamPPM.Instrument (SurgeryPlan)
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.PauliRotation (projHalf)

theorem CheckedMeasurement.valid (m : CheckedMeasurement) :
    m.protocol.Valid m.code m.declarations m.environment :=
  (m.protocol.check_iff m.code m.declarations m.environment).mp m.checked

theorem CheckedMeasurement.accepted (m : CheckedMeasurement) :
    checkMeasurement m.code m.declarations m.environment m.factors m.protocol.program = true := by
  simp [checkMeasurement, Protocol.read_program, m.checked, m.matched]

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A proof-carrying measurement certificate supplies both independently checked source
addressing and the exact target instrument, for any realization satisfying the code-state laws. -/
theorem CheckedMeasurement.correct (m : CheckedMeasurement) (model : OperatorModel d)
    (ρ : Matrix d d ℂ)
    (hvalid : (m.protocol.plan model m.code m.environment).ValidFor ρ) :
    ∃ P, sourceObservable model m.code m.environment m.factors = some P ∧
      ∀ b, denoteMeasurement model m.code m.environment m.protocol.program ρ b =
        some (projHalf P b * ρ * projHalf P b) := by
  let P := (m.protocol.plan model m.code m.environment).observable
  have hsource := checked_source_observable model m.code m.environment m.factors
    m.protocol m.matched
  refine ⟨P, hsource, ?_⟩
  intro b
  apply checked_measurement_correct model m.code m.declarations m.environment m.factors
    m.protocol.program P ρ b m.accepted hsource
  intro p hp
  have heq : p = m.protocol := Option.some.inj (hp.symm.trans m.protocol.read_program)
  subst p
  exact hvalid

#verify_clean CheckedMeasurement.valid
#verify_clean CheckedMeasurement.accepted
#verify_clean CheckedMeasurement.correct

end FormalRV.Compile.ValidationTraversal
