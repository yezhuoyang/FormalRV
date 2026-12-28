import FormalRV.Compile.Execution.ExecutionMatch
import FormalRV.Compile.Execution.AddressedExecution

/-!
# Concrete quantum laws for the execution matcher

This module gives the execution matcher its concrete quantum laws. The source leaf interpreter
`sourceLeaf` reads only the source context and source factors; its target counterpart reads the
independently expanded QEC protocol and record selectors. Accepted signed supports derive all matrix
hypotheses (`Atom.correct`, `derivation_correct`), and `checked_execution_correct` is the
translation-validation theorem: every virtual placement, loop count and finite call depth is
quantified, and acceptance and initial membership in the global addressed parent code spaces are the
only premises. Preparation and synthesis are explicit unsupported leaves in this measurement/frame
fragment.
-/

namespace FormalRV.Compile.ExecutionLaws

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Compile.TranslationValidation
open FormalRV.Compile.ExecutionSimulation
open FormalRV.Compile.ExecutionMatch
open FormalRV.Compile.AddressedPauliMatrix (Placement Density)
open FormalRV.PauliRotation (projHalf)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The source interpretation never reads target instructions or a target environment. -/
noncomputable def sourceLeaf (model : OperatorModel d) (code : CodeBlock)
    (addressing : Addressing) : Instrument.LeafAlgebra (Matrix d d ℂ) := fun ctx program state ↦
  match program with
  | .meas qubit destination =>
      match groundSource code addressing ctx (ordinaryFactors qubit) with
      | none => .error .unsupportedLeaf
      | some factors => Instrument.sourceMeasurement
          (Instrument.sourcePlan (model.product code factors)) .c (ctx.index destination) state
  | .measP factors destination =>
      match groundSource code addressing ctx factors with
      | none => .error .unsupportedLeaf
      | some target => Instrument.sourceMeasurement
          (Instrument.sourcePlan (model.product code target)) destination.reg
          (ctx.index destination.idx) state
  | .ppmRot negative factors exponent _ _ _ _ _ =>
      match groundSource code addressing ctx factors with
      | none => .error .unsupportedLeaf
      | some target =>
          let U := FormalRV.PauliRotation.rotOf
            (RotationPrimitive.angle negative (ctx.index exponent))
            (model.product code target)
          .ok [{ state with quantum := U * state.quantum * U.conjTranspose }]
  | .frameP factors =>
      match groundSource code addressing ctx factors with
      | none => .error .unsupportedLeaf
      | some target =>
          let F := model.product code target
          .ok [{ state with quantum := F * state.quantum * F.conjTranspose }]
  | _ => .error .unsupportedLeaf

omit [Fintype d] [DecidableEq d] in
private theorem observe_measured (records : Records) (initial : CReg → Nat → Bool)
    (state : TargetExecution.State (Matrix d d ℂ)) (reg : CReg) (index : Nat)
    (pair : TargetExecution.Pair) (outcome : Bool) (ρ : Matrix d d ℂ)
    (hfresh : pair ∉ records.used) :
    observe (records.bind reg index pair) initial
        { state.write pair outcome with quantum := ρ } =
      Instrument.measuredState (observe records initial state) reg index outcome ρ := by
  rw [observe_quantum, observe_bind_write records initial state reg index pair outcome hfresh]
  rfl

theorem run_one (leaf : TargetExecution.Action → TargetExecution.Step α)
    (action : TargetExecution.Action) (state : TargetExecution.State α) :
    TargetExecution.run leaf [action] state = leaf action state := by
  simp [TargetExecution.run]

/-- Every syntactically matched atom has a derived channel and record law. No local quantum
equivalence hypothesis is supplied: the signed-support check and source-factor match prove it. -/
theorem Atom.correct (code : CodeBlock) (decls : List (String × String × Nat))
    (addressing : Addressing) (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density width))
    {before after : Records} {program : SourceExecution.Action} {action : TargetExecution.Action}
    (matched : Atom code decls addressing before program action after)
    (hquantum : AddressedExecution.checkExecutionAction code width place inventory action = true) :
    Simulates (sourceLeaf (AddressedExecution.model width place) code addressing)
      (TargetExecution.densityLeaf (AddressedExecution.model width place) code delivery)
      (AddressedExecution.GlobalSpace code width place inventory) initial before after program
      [action] := by
  intro state hs
  constructor
  · rw [run_one]
    cases matched with
    | @meas ctx qubit destination environment protocol hp hf hr =>
        rw [AddressedExecution.checked_measurement_leaf code width place inventory
          environment protocol delivery state hquantum hs]
        simp only [SourceExecution.run, sourceLeaf, hf, Instrument.sourceMeasurement,
          Instrument.sourcePlan, List.map_map]
        congr 1
        apply List.map_congr_left
        intro b hb
        exact (observe_measured before initial state .c (ctx.index destination)
          (finalPair environment protocol) b _ hr).symm
    | @measP ctx factors destination environment protocol hp hf hr =>
        rw [AddressedExecution.checked_measurement_leaf code width place inventory
          environment protocol delivery state hquantum hs]
        simp only [SourceExecution.run, sourceLeaf, hf, Instrument.sourceMeasurement,
          Instrument.sourcePlan, List.map_map]
        congr 1
        apply List.map_congr_left
        intro b hb
        exact (observe_measured before initial state destination.reg (ctx.index destination.idx)
          (finalPair environment protocol) b _ hr).symm
    | @rotation ctx negative factors exponent magic ancLo ancHi bitLo bitHi request hf hm =>
        simp only [SourceExecution.run, sourceLeaf, hf, TargetExecution.densityLeaf,
          hm.1, hm.2.1, List.map_cons, List.map_nil]
        rfl
    | @frame ctx factors target hf =>
        simp only [SourceExecution.run, sourceLeaf, hf, TargetExecution.densityLeaf,
          List.map_cons, List.map_nil]
        rfl
    | @conditional guardContext site frameContext factors pair target hselector hf =>
        simp only [SourceExecution.run,
          observe_selector before initial state site.reg (guardContext.index site.idx) pair
          hselector, sourceLeaf, hf, TargetExecution.densityLeaf, List.map_cons, List.map_nil]
        cases state.outcomes pair <;> rfl
  · rw [run_one]
    exact AddressedExecution.checked_densityLeaf_preserves code width place inventory delivery
      action state hquantum hs

/-- Every action in a derivation must satisfy its concrete operator certificate. The induction
retains this condition for both halves of a sequence rather than assuming later codespaces. -/
theorem derivation_correct (code : CodeBlock) (decls : List (String × String × Nat))
    (addressing : Addressing) (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density width))
    {before after : Records} {program : SourceExecution.Action}
    {instructions : List TargetExecution.Action}
    (checked : Derivation (Atom code decls addressing) before program instructions after)
    (hquantum : ∀ action ∈ instructions,
      AddressedExecution.checkExecutionAction code width place inventory action = true) :
    Simulates (sourceLeaf (AddressedExecution.model width place) code addressing)
      (TargetExecution.densityLeaf (AddressedExecution.model width place) code delivery)
      (AddressedExecution.GlobalSpace code width place inventory) initial before after program
      instructions := by
  induction checked with
  | skip records => exact simulates_skip _ _ _ _ _
  | @leaf before after program instruction matched =>
      exact Atom.correct code decls addressing width place inventory initial delivery matched
        (hquantum instruction List.mem_cons_self)
  | @seq before middle after first second left right a b iha ihb =>
      exact simulates_seq _ _ _ _ before middle after first second left right
        (iha (fun action hm ↦ hquantum action (List.mem_append_left right hm)))
        (ihb (fun action hm ↦ hquantum action (List.mem_append_right left hm)))

/-- Quantum correctness for the actual source AST and target AST. Every scalar environment,
virtual placement, loop count, and finite call depth is quantified; acceptance and initial
codespace membership are the premises. This is a translation-validation theorem, with no
assumed matrix laws, intermediate-state invariants, or whole-program compiler equality. -/
theorem checked_execution_correct (code : CodeBlock) (decls : List (String × String × Nat))
    (addressing : Addressing) (width : Nat) (place : Placement) (inventory : List GroundFactor)
    (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair → TargetExecution.Step (Density width))
    (sourceGadgets : PPMGadgetEnv) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget)
    (sourceContext : Instrument.Context) (targetContext : TargetExecution.Context)
    (sourceProgram : QParamPPMAST) (targetProgram : FormalRV.QParamQEC.Syntax.Prog)
    (sourceFuel targetFuel budget : Nat) (instructions : List TargetExecution.Action)
    (expanded : TargetExecution.expand targetGadgets budget targetFuel targetContext
      targetProgram.spine = .ok instructions)
    (before : Records)
    (hmatched : ExecutionMatch.check code decls addressing before
      (SourceExecution.expand sourceGadgets sourceFuel sourceContext sourceProgram) instructions =
      true)
    (hquantum : instructions.all
      (AddressedExecution.checkExecutionAction code width place inventory) = true)
    (state : TargetExecution.State (Density width))
    (hs : AddressedExecution.GlobalSpace code width place inventory state.quantum) :
    ∃ after outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model width place) code delivery)
        targetGadgets budget targetFuel targetContext targetProgram state = .ok outputs ∧
      Instrument.eval (sourceLeaf (AddressedExecution.model width place) code addressing)
          sourceGadgets sourceFuel sourceContext sourceProgram (observe before initial state) =
        .ok (outputs.map (observe after initial)) ∧
      Valid (AddressedExecution.GlobalSpace code width place inventory) outputs := by
  obtain ⟨after, matched⟩ := ExecutionMatch.check_sound code decls addressing before _ _ hmatched
  have hq := List.all_eq_true.mp hquantum
  have result := derivation_correct code decls addressing width place inventory initial delivery
    matched hq state hs
  rw [SourceExecution.run_expand] at result
  refine ⟨after, _, ?_, result⟩
  simp only [TargetExecution.denote, expanded, Except.map]

#verify_clean Atom.correct
#verify_clean derivation_correct
#verify_clean checked_execution_correct

end FormalRV.Compile.ExecutionLaws
