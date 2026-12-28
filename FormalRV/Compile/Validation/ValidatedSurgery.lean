import FormalRV.Compile.Validation.TranslationValidation
import FormalRV.QParamPPM.Instrument

/-!
# Accepted QEC blocks bridged to the quantum instrument

This module is the bridge from an accepted, exported OCaml QEC block to the proved quantum
instrument. Source factors are interpreted independently by an `OperatorModel`, after the checked
logical-to-block addressing map (`sourceObservable`, `denoteMeasurement`).
`checked_measurement_correct` shows that accepted concrete instructions implement the independently
interpreted source product, and `checked_measurement_records` that they preserve the selected source
register and bit. The physical realization of a base code remains an explicit parameter; checking
syntax does not prove that an external decoder, encoder, or magic-state factory meets its physical
contract.
-/

namespace FormalRV.Compile.TranslationValidation

open FormalRV.QParamQEC.Syntax
open FormalRV.QParamPPM (PFactorS)
open FormalRV.QParamPPM.Instrument
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.PauliRotation (projHalf)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A physical interpretation of addressed logical factors and the declared parent checks.
These maps must use the code's actual signed logical representatives. No geometry is assumed. -/
structure OperatorModel (d : Type*) where
  factor : CodeBlock → GroundFactor → Matrix d d ℂ
  parentChecks : CodeBlock → (String × Nat) → List (Matrix d d ℂ)

noncomputable def OperatorModel.product (model : OperatorModel d) (code : CodeBlock)
    (fs : List GroundFactor) : Matrix d d ℂ :=
  (fs.map (model.factor code)).foldl (· * ·) 1

noncomputable def sourceObservable (model : OperatorModel d) (code : CodeBlock)
    (e : Environment) (fs : List PFactorS) : Option (Matrix d d ℂ) :=
  (sourceTarget code e fs).map (model.product code)

noncomputable def Protocol.plan (p : Protocol) (model : OperatorModel d) (code : CodeBlock)
    (e : Environment) : SurgeryPlan d :=
  { observable := model.product code (groundTarget e p.target)
    parents := (parents e p.target).flatMap (model.parentChecks code)
    parentRounds := e.eval p.rounds
    precedingRounds := e.eval p.rounds - 1 }

/-- Denote the recognized instructions, including the compiler's extraction order, with
internal connection/bare/split results summed and the public XOR outcome retained. -/
noncomputable def denoteMeasurement (model : OperatorModel d) (code : CodeBlock)
    (e : Environment) (program : Prog) (ρ : Matrix d d ℂ) (b : Bool) :
    Option (Matrix d d ℂ) :=
  (read program).map fun p =>
    let plan := p.plan model code e
    runRepeatedThenParents (List.replicate plan.parentRounds plan.parents).flatten
      plan.precedingRounds plan.observable ρ b

theorem checked_source_observable (model : OperatorModel d) (code : CodeBlock)
    (e : Environment) (fs : List PFactorS) (p : Protocol)
    (h : p.matchesSource code e fs = true) :
    sourceObservable model code e fs = some (p.plan model code e).observable := by
  simp only [Protocol.matchesSource, decide_eq_true_eq] at h
  simp [sourceObservable, h, Protocol.plan]

/-- Accepted concrete instructions implement the independently interpreted source product.
The remaining hypotheses are operator/code-state hypotheses, not compiler-output equations. -/
theorem checked_measurement_correct (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment) (fs : List PFactorS)
    (program : Prog) (P ρ : Matrix d d ℂ) (b : Bool)
    (hcheck : checkMeasurement code decls e fs program = true)
    (hsource : sourceObservable model code e fs = some P)
    (hvalid : ∀ p, read program = some p → (p.plan model code e).ValidFor ρ) :
    denoteMeasurement model code e program ρ b = some (projHalf P b * ρ * projHalf P b) := by
  obtain ⟨p, hp, _, hmatch⟩ := checkMeasurement_sound code decls e fs program hcheck
  have hP : (p.plan model code e).observable = P := by
    have heq : sourceObservable model code e fs = some (p.plan model code e).observable := by
      simp [sourceObservable, hmatch, Protocol.plan]
    exact Option.some.inj (heq.symm.trans hsource)
  have hv := hvalid p hp
  simp only [denoteMeasurement, hp, Option.map_some]
  rw [runRepeatedThenParentRounds_eq_source _ _ _ _ ρ hv.1 hv.2.1 b hv.2.2, hP]

/-- The same accepted output preserves the selected source register and bit in each branch.
This can be supplied directly as a local contract to `Instrument.eval_contract`. -/
theorem checked_measurement_records (model : OperatorModel d) (code : CodeBlock)
    (decls : List (String × String × Nat)) (e : Environment) (fs : List PFactorS)
    (program : Prog) (p : Protocol) (reg : FormalRV.QParamPPM.CReg) (i : Nat)
    (s : State (Matrix d d ℂ))
    (hcheck : checkMeasurement code decls e fs program = true)
    (hp : read program = some p) (hvalid : (p.plan model code e).ValidFor s.quantum) :
    sourceObservable model code e fs = some (p.plan model code e).observable ∧
    surgeryMeasurement (p.plan model code e) reg i s =
      sourceMeasurement (p.plan model code e) reg i s := by
  obtain ⟨q, hq, _, hmatch⟩ := checkMeasurement_sound code decls e fs program hcheck
  have hqp : q = p := Option.some.inj (hq.symm.trans hp)
  subst q
  constructor
  · simp [sourceObservable, hmatch, Protocol.plan]
  · exact surgeryMeasurement_eq_source _ reg i s hvalid

#verify_clean checked_source_observable
#verify_clean checked_measurement_correct
#verify_clean checked_measurement_records

end FormalRV.Compile.TranslationValidation
