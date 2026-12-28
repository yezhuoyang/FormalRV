import FormalRV.Compile.Execution.ExecutionObservation
import FormalRV.Compile.Execution.CanonicalInput

/-!
# Canonical source registers fixed before the encoder

Canonical source registers are fixed before an encoder is chosen: resolved `q[i]` is wire `i`, and
`anc[i]` is wire `dataCapacity + i`. The capacity is explicit, allowing unused logical slots in the
last high-rate data block. A finite check (`checkLeaf`, `check`, `check_sound`) prevents an
otherwise valid encoder and virtual layout from silently permuting the caller's logical input; it
compares source indices, not physical block numbers, so gadget placement and embedding retain their
source meaning. A `Certificate` gives `Certificate.declared_input` and `Certificate.correct`.
-/

namespace FormalRV.Compile.CanonicalSourceExecution

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock SourceFile File)
open TranslationValidation
open ExecutionMatch
open AddressedPauliMatrix (Placement Density)
open SignedPauliMatrix
open ExactCodeEncoder (logicalWord)
open ExecutionSimulation (observe)
open EncodingIsometry (encodeDensity)

abbrev Word := FormalRV.PPM.Prog.PKind × Nat

def sourceWord (dataCapacity logicalWidth : Nat) (ctx : Instrument.Context)
    (f : PFactorS) : Option Word := do
  let index ← (ctx.site f.reg f.qubit).toOption
  let wire := match f.reg with | .q => index | .anc => dataCapacity + index
  if wire < logicalWidth ∧ (f.reg = .q → index < dataCapacity) then
    some (f.kind, wire)
  else none

def sourceWords (dataCapacity logicalWidth : Nat) (ctx : Instrument.Context)
    (factors : List PFactorS) : Option (List Word) :=
  factors.mapM (sourceWord dataCapacity logicalWidth ctx)

noncomputable def product (logicalWidth : Nat) (words : List Word) :=
  (words.map fun w ↦ signedMatrix logicalWidth (logicalWord logicalWidth w.1 w.2)).prod

/-- This algebra depends only on source syntax and the declared logical register capacity. -/
noncomputable def sourceLeaf (dataCapacity logicalWidth : Nat) :
    Instrument.LeafAlgebra (Density logicalWidth) := fun ctx program state ↦
  match program with
  | .meas qubit destination =>
      match sourceWords dataCapacity logicalWidth ctx (ordinaryFactors qubit) with
      | none => .error .unsupportedLeaf
      | some words => Instrument.sourceMeasurement
        (Instrument.sourcePlan (product logicalWidth words))
          .c (ctx.index destination) state
  | .measP factors destination =>
      match sourceWords dataCapacity logicalWidth ctx factors with
      | none => .error .unsupportedLeaf
      | some words => Instrument.sourceMeasurement
        (Instrument.sourcePlan (product logicalWidth words))
          destination.reg (ctx.index destination.idx) state
  | .ppmRot negative factors exponent _ _ _ _ _ =>
      match sourceWords dataCapacity logicalWidth ctx factors with
      | none => .error .unsupportedLeaf
      | some target =>
          let U := FormalRV.PauliRotation.rotOf
            (RotationPrimitive.angle negative (ctx.index exponent))
            (product logicalWidth target)
          .ok [{ state with quantum := U * state.quantum * U.conjTranspose }]
  | .frameP factors =>
      match sourceWords dataCapacity logicalWidth ctx factors with
      | none => .error .unsupportedLeaf
      | some words =>
          let F := product logicalWidth words
          .ok [{ state with quantum := F * state.quantum * F.conjTranspose }]
  | _ => .error .unsupportedLeaf

def groundedWords (code : CodeBlock) (addressing : Addressing)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) (ctx : Instrument.Context)
    (factors : List PFactorS) : Option (List Word) :=
  (groundSource code addressing ctx factors).map
    (List.map fun f ↦ (f.2.2.2, w.logicalWire f))

def checkLeaf (code : CodeBlock) (addressing : Addressing)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) (dataCapacity : Nat)
    (ctx : Instrument.Context) (program : QParamPPMAST) : Bool :=
  match ExecutionEncoding.leafFactors program with
  | none => true
  | some factors => decide (groundedWords code addressing w ctx factors =
      sourceWords dataCapacity logicalWidth ctx factors)

theorem grounded_product (code : CodeBlock)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) (fs : List GroundFactor) :
    (ExecutionEncoding.logicalModel w).product code fs =
      product logicalWidth (fs.map fun f ↦ (f.2.2.2, w.logicalWire f)) := by
  simp only [OperatorModel.product, ← List.prod_eq_foldl, product, List.map_map,
    Function.comp_def, ExecutionEncoding.logicalModel]

set_option backward.isDefEq.respectTransparency false in
theorem checkLeaf_sound (code : CodeBlock) (addressing : Addressing)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) (dataCapacity : Nat)
    (ctx : Instrument.Context) (program : QParamPPMAST)
    (h : checkLeaf code addressing w dataCapacity ctx program = true) :
    ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel w) code addressing ctx program =
      sourceLeaf dataCapacity logicalWidth ctx program := by
  cases program <;> try rfl
  all_goals
    simp only [checkLeaf, ExecutionEncoding.leafFactors, decide_eq_true_eq, groundedWords] at h
    funext state
    simp only [ExecutionLaws.sourceLeaf, sourceLeaf]
    split <;> rename_i hground
    all_goals simp only [← h, hground, Option.map_none, Option.map_some, grounded_product]

def check (code : CodeBlock) (addressing : Addressing)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) (dataCapacity : Nat) :
    SourceExecution.Action → Bool
  | .skip | .error _ => true
  | .leaf ctx program => checkLeaf code addressing w dataCapacity ctx program
  | .seq first second => check code addressing w dataCapacity first &&
      check code addressing w dataCapacity second
  | .guard _ _ body => check code addressing w dataCapacity body
  | .guardNot _ _ body => check code addressing w dataCapacity body

theorem check_sound (code : CodeBlock) (addressing : Addressing)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) (dataCapacity : Nat)
    (action : SourceExecution.Action) (h : check code addressing w dataCapacity action = true) :
    SourceExecution.run (ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel w) code
    addressing) action = SourceExecution.run (sourceLeaf dataCapacity logicalWidth) action := by
  induction action with
  | skip => rfl
  | error _ => rfl
  | leaf ctx program => exact checkLeaf_sound code addressing w dataCapacity ctx program h
  | seq first second ihf ihs =>
      simp only [check, Bool.and_eq_true] at h
      simp only [SourceExecution.run, ihf h.1, ihs h.2]
  | guard ctx site body ih =>
      simp only [SourceExecution.run, ih h]
  | guardNot ctx site body ih =>
      simp only [SourceExecution.run, ih h]

theorem eval_correct (code : CodeBlock) (addressing : Addressing)
    (w : ExecutionEncoding.Witness physicalWidth logicalWidth) (dataCapacity : Nat)
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context) (program : QParamPPMAST)
    (h : check code addressing w dataCapacity (SourceExecution.expand gadgets fuel ctx program) =
    true) :
    Instrument.eval (ExecutionLaws.sourceLeaf (ExecutionEncoding.logicalModel w) code addressing)
      gadgets fuel ctx program =
      Instrument.eval (sourceLeaf dataCapacity logicalWidth) gadgets fuel ctx program := by
  rw [← SourceExecution.run_expand, ← SourceExecution.run_expand]
  exact check_sound code addressing w dataCapacity _ h

/-- The canonical endpoint makes the extra input-layout check mandatory. -/
structure Certificate (source : SourceFile) (target : File) (environment : Environment)
    (physicalWidth logicalWidth dataCapacity : Nat) (place : Placement)
    (inventory : List GroundFactor) (loopBudget callFuel syntaxBudget : Nat) where
  encoded : EncodedExecution.Certificate source target environment physicalWidth logicalWidth place
    inventory loopBudget callFuel syntaxBudget
  capacity : dataCapacity ≤ logicalWidth
  canonical : check encoded.ranked.execution.code (CheckedExecution.addressing environment)
    encoded.encoding.witness dataCapacity
    (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
      encoded.ranked.execution.body) = true
  input : CanonicalInput.Certificate source encoded.ranked.execution.code environment
    physicalWidth logicalWidth dataCapacity place inventory encoded.encoding.witness

def certify (source : SourceFile) (target : File) (environment : Environment)
    (physicalWidth logicalWidth dataCapacity : Nat) (place : Placement)
    (inventory : List GroundFactor) (rankProducer : RankedExecution.WitnessProducer)
    (encoding : ExecutionEncoding.Witness physicalWidth logicalWidth)
    (loopBudget : Nat := 1000) (callFuel : Nat := 100) (syntaxBudget : Nat := 1000) :
    Except String (Certificate source target environment physicalWidth logicalWidth
      dataCapacity place inventory loopBudget callFuel syntaxBudget) := do
  let encoded ← EncodedExecution.certify source target environment physicalWidth logicalWidth place
    inventory rankProducer encoding loopBudget callFuel syntaxBudget
  if hc : dataCapacity ≤ logicalWidth then
    if h : check encoded.ranked.execution.code (CheckedExecution.addressing environment)
        encoded.encoding.witness dataCapacity
        (SourceExecution.expand source.gadgets callFuel (CheckedExecution.sourceContext environment)
          encoded.ranked.execution.body) = true then
      if hi : CanonicalInput.check source encoded.ranked.execution.code environment dataCapacity
          place inventory encoded.encoding.witness = true then
        return ⟨encoded, hc, h, ⟨hi⟩⟩
      else throw "canonical source: declared inputs lack canonical encoded block coverage"
    else throw "canonical source: virtual encoding layout changes a source register index"
  else throw "canonical source: data capacity exceeds the logical input width"

theorem Certificate.declared_input
    (c : Certificate source target environment physicalWidth logicalWidth dataCapacity place
    inventory loopBudget callFuel syntaxBudget) :
    ∃ width, source.progQubits = some width ∧
      environment.dataOffset + width.eval environment.vars environment.arrays ≤ dataCapacity ∧
      dataCapacity ≤ logicalWidth := by
  obtain ⟨width, hw⟩ := c.input.header
  exact ⟨width, hw, (c.input.header_bounds hw).2⟩

theorem Certificate.correct
    {source : SourceFile} {target : File} {environment : Environment}
    {physicalWidth logicalWidth dataCapacity : Nat} {place : Placement}
    {inventory : List GroundFactor} {loopBudget callFuel syntaxBudget : Nat}
    (c : Certificate source target environment physicalWidth logicalWidth dataCapacity place
    inventory loopBudget callFuel syntaxBudget)
    (initial : CReg → Nat → Bool)
    (delivery : MagicSpecies → String → TargetExecution.Pair →
    TargetExecution.Step (Density physicalWidth))
    (ρ : Density logicalWidth) (outcomes : TargetExecution.Pair → Bool) :
    ∃ after logicalOutputs,
      Instrument.eval (sourceLeaf dataCapacity logicalWidth) source.gadgets callFuel
          (CheckedExecution.sourceContext environment) c.encoded.ranked.execution.body
          (observe {} initial { quantum := ρ, outcomes := outcomes }) = .ok logicalOutputs ∧
      (TargetExecution.denote
          (TargetExecution.densityLeaf (AddressedExecution.model physicalWidth place)
            c.encoded.ranked.execution.code delivery)
          target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
          target.body { quantum := encodeDensity c.encoded.encoding.matrix ρ, outcomes := outcomes }).map
        (List.map (fun branch ↦ ExecutionObservation.decodeState c.encoded.encoding.matrix
          (observe after initial branch))) = .ok logicalOutputs := by
  have result := ExecutionObservation.logical_execution_correct c.encoded initial delivery ρ
    outcomes
  rw [eval_correct _ _ _ _ _ _ _ _ c.canonical] at result
  exact result

#verify_clean grounded_product
#verify_clean checkLeaf_sound
#verify_clean check_sound
#verify_clean eval_correct
#verify_clean Certificate.declared_input
#verify_clean Certificate.correct

end FormalRV.Compile.CanonicalSourceExecution
