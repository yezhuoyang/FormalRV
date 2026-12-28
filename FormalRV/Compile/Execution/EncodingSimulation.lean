import FormalRV.Compile.Execution.ExecutionLaws
import FormalRV.Compile.Code.EncodingIsometry

/-!
# Transporting a source execution between logical and encoded spaces

This module transports an entire source execution between logical and encoded Hilbert spaces
(`stateMap`). The proof preserves branch order, all C/M records, lazy guards, loop expansion and
resolved calls (`run_natural`, `measured_map`, `sourceLeaf_natural`, `eval_natural`). Its local
obligations are Pauli intertwiners (`Compatible`, `ProductCompatible`), not assumed source/target
channel equalities.
-/

namespace FormalRV.Compile.EncodingSimulation

open FormalRV.QParamPPM
open FormalRV.Compile.EncodingIsometry
open FormalRV.Compile.ExecutionMatch
open FormalRV.Compile.TranslationValidation

variable {L P : Type*} [Fintype L] [Fintype P] [DecidableEq L] [DecidableEq P]

noncomputable def stateMap (E : Matrix P L ℂ) (state : Instrument.State (Matrix L L ℂ)) :
    Instrument.State (Matrix P P ℂ) :=
  { quantum := encodeDensity E state.quantum, records := state.records }

def Compatible (leaf : Instrument.Context → QParamPPMAST → Prop) : SourceExecution.Action → Prop
  | .skip => True
  | .error _ => True
  | .leaf ctx program => leaf ctx program
  | .seq first second => Compatible leaf first ∧ Compatible leaf second
  | .guard _ _ body => Compatible leaf body
  | .guardNot _ _ body => Compatible leaf body

private theorem collect_map (f : Instrument.Step α) (g : Instrument.Step β)
    (transform : Instrument.State α → Instrument.State β) (states : List (Instrument.State α))
    (h : ∀ state, g (transform state) = (f state).map (List.map transform)) :
    Instrument.collect g (states.map transform) =
      (Instrument.collect f states).map (List.map transform) := by
  induction states with
  | nil => rfl
  | cons state rest ih =>
      simp only [List.map_cons, Instrument.collect, h, ih]
      cases hf : f state <;> cases ht : Instrument.collect f rest <;>
        simp [Except.map, List.map_append]

set_option backward.isDefEq.respectTransparency false in
omit [Fintype P] [DecidableEq L] [DecidableEq P] in
theorem run_natural (logical : Instrument.LeafAlgebra (Matrix L L ℂ))
    (physical : Instrument.LeafAlgebra (Matrix P P ℂ)) (E : Matrix P L ℂ)
    (leaf : Instrument.Context → QParamPPMAST → Prop)
    (hl : ∀ ctx program, leaf ctx program → ∀ state,
      physical ctx program (stateMap E state) =
        (logical ctx program state).map (List.map (stateMap E)))
    (action : SourceExecution.Action) (ha : Compatible leaf action)
    (state : Instrument.State (Matrix L L ℂ)) :
    SourceExecution.run physical action (stateMap E state) =
      (SourceExecution.run logical action state).map (List.map (stateMap E)) := by
  induction action generalizing state with
  | skip => rfl
  | error reason => rfl
  | leaf ctx program => exact hl ctx program ha state
  | seq first second ihf ihs =>
      simp only [SourceExecution.run, ihf ha.1, Instrument.follow]
      cases hf : SourceExecution.run logical first state with
      | error reason => rfl
      | ok states =>
          exact collect_map _ _ _ states (fun next ↦ ihs ha.2 next)
  | guard ctx site body ih =>
      simp only [SourceExecution.run, stateMap]
      split
      · exact ih ha state
      · rfl
  | guardNot ctx site body ih =>
      simp only [SourceExecution.run, stateMap]
      split
      · rfl
      · exact ih ha state

/-- Exactly the grounded products used by a source leaf must intertwine. Unsupported source
leaves still return errors on both sides; this predicate never turns one into an executable leaf. -/
def ProductCompatible (logical : OperatorModel L) (physical : OperatorModel P)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (addressing : Addressing) (E : Matrix P L ℂ)
    (ctx : Instrument.Context) (program : QParamPPMAST) : Prop :=
  let factors := match program with
    | .meas qubit _ => some (ordinaryFactors qubit)
    | .measP factors _ | .frameP factors | .ppmRot _ factors _ _ _ _ _ _ => some factors
    | _ => none
  match factors.bind (groundSource code addressing ctx) with
  | none => True
  | some fs => (physical.product code fs * E = E * logical.product code fs) ∧
      (E.conjTranspose * physical.product code fs = logical.product code fs * E.conjTranspose)

omit [Fintype P] [DecidableEq L] [DecidableEq P] in
private theorem measured_map (E : Matrix P L ℂ) (state : Instrument.State (Matrix L L ℂ))
    (reg : CReg) (index : Nat) (outcome : Bool) (ρ : Matrix L L ℂ) :
    stateMap E (Instrument.measuredState state reg index outcome ρ) =
      Instrument.measuredState (stateMap E state) reg index outcome (encodeDensity E ρ) := rfl

theorem sourceLeaf_natural (logical : OperatorModel L) (physical : OperatorModel P)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (addressing : Addressing) (E : Matrix P L ℂ)
    (ctx : Instrument.Context) (program : QParamPPMAST)
    (h : ProductCompatible logical physical code addressing E ctx program)
    (state : Instrument.State (Matrix L L ℂ)) :
    ExecutionLaws.sourceLeaf physical code addressing ctx program (stateMap E state) =
      (ExecutionLaws.sourceLeaf logical code addressing ctx program state).map
        (List.map (stateMap E)) := by
  cases program <;> try rfl
  case meas qubit destination =>
    cases hg : groundSource code addressing ctx (ordinaryFactors qubit) with
    | none => simp [ExecutionLaws.sourceLeaf, hg, Except.map]
    | some fs =>
        have hi : (physical.product code fs * E = E * logical.product code fs) ∧
            (E.conjTranspose * physical.product code fs = logical.product code fs *
            E.conjTranspose) := by
          simpa [ProductCompatible, hg] using h
        simp only [ExecutionLaws.sourceLeaf, hg, Instrument.sourceMeasurement,
          Instrument.sourcePlan, Except.map, List.map_map]
        congr 1
        apply List.map_congr_left
        intro outcome _
        simp only [Function.comp_apply, measured_map]
        congr 1
        exact measurement_transport_bilateral E _ _ hi.1 hi.2 outcome state.quantum
  case measP factors destination =>
    cases hg : groundSource code addressing ctx factors with
    | none => simp [ExecutionLaws.sourceLeaf, hg, Except.map]
    | some fs =>
        have hi : (physical.product code fs * E = E * logical.product code fs) ∧
            (E.conjTranspose * physical.product code fs = logical.product code fs *
            E.conjTranspose) := by
          simpa [ProductCompatible, hg] using h
        simp only [ExecutionLaws.sourceLeaf, hg, Instrument.sourceMeasurement,
          Instrument.sourcePlan, Except.map, List.map_map]
        congr 1
        apply List.map_congr_left
        intro outcome _
        simp only [Function.comp_apply, measured_map]
        congr 1
        exact measurement_transport_bilateral E _ _ hi.1 hi.2 outcome state.quantum
  case frameP factors =>
    cases hg : groundSource code addressing ctx factors with
    | none => simp [ExecutionLaws.sourceLeaf, hg, Except.map]
    | some fs =>
        have hi : (physical.product code fs * E = E * logical.product code fs) ∧
            (E.conjTranspose * physical.product code fs = logical.product code fs *
            E.conjTranspose) := by
          simpa [ProductCompatible, hg] using h
        simp only [ExecutionLaws.sourceLeaf, hg, Except.map, List.map_cons, List.map_nil,
          stateMap]
        congr 3
        exact conjugation_transport E _ _ hi.1 state.quantum

  case ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi =>
    cases hg : groundSource code addressing ctx factors with
    | none => simp [ExecutionLaws.sourceLeaf, hg, Except.map]
    | some fs =>
      have hi : physical.product code fs * E = E * logical.product code fs := by
        have hh := h
        simp only [ProductCompatible, Option.bind_some, hg] at hh
        exact hh.1
      have hu := RotationPrimitive.intertwines E _ _ hi
        (RotationPrimitive.angle negative (ctx.index exponent))
      simp only [ExecutionLaws.sourceLeaf, hg, Except.map, List.map_cons, List.map_nil, stateMap]
      congr 3
      exact conjugation_transport E _ _ hu state.quantum

/-- The source AST is the original parametric tree, with its own environments and call table. -/
theorem eval_natural (logical : OperatorModel L) (physical : OperatorModel P)
    (code : FormalRV.QParamQEC.Syntax.CodeBlock) (addressing : Addressing) (E : Matrix P L ℂ)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context) (program : QParamPPMAST)
    (h : Compatible (ProductCompatible logical physical code addressing E)
      (SourceExecution.expand gadgets fuel ctx program))
    (state : Instrument.State (Matrix L L ℂ)) :
    Instrument.eval (ExecutionLaws.sourceLeaf physical code addressing) gadgets fuel ctx program
        (stateMap E state) =
      (Instrument.eval (ExecutionLaws.sourceLeaf logical code addressing) gadgets fuel ctx program
      state).map (List.map (stateMap E)) := by
  rw [← SourceExecution.run_expand, ← SourceExecution.run_expand]
  exact run_natural _ _ E _ (sourceLeaf_natural logical physical code addressing E) _ h state

#verify_clean run_natural
#verify_clean sourceLeaf_natural
#verify_clean eval_natural

end FormalRV.Compile.EncodingSimulation
