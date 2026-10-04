import FormalRV.Compile.Preparation.CanonicalPreparationExecution

/-!
Operational readout consequences of the preparation certificate. The final observation is
fixed to the newest declared physical output ports. Its Gram equation and exact X/Z action
imply equality of physical and canonical logical readout probabilities, including sequential
postselection. No additional codespace premise is needed after the readout starts.
-/

namespace FormalRV.Compile.PreparationReadout

open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.PPM.Prog (PKind)
open TranslationValidation (GroundFactor)
open AddressedPauliMatrix (Placement Density)
open PreparationExecution (Ports)
open ObservedPreparationExecution (Kraus)
open PreparationTrace (gram projector)
open FormalRV.PauliRotation (projHalf)
open scoped BigOperators

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]

omit [DecidableEq P] in
theorem gram_commutes (a : Kraus P L) (physical : Matrix P P ℂ)
    (logical : Matrix L L ℂ)
    (left : ∀ i, a.operator i * physical = logical * a.operator i)
    (right : ∀ i, physical * (a.operator i).conjTranspose =
      (a.operator i).conjTranspose * logical) :
    gram a * physical = physical * gram a := by
  simp only [gram, Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc, left i, ← Matrix.mul_assoc, ← right i, Matrix.mul_assoc]

theorem gram_fixed (a : Kraus P L) (checks : List (Matrix P P ℂ))
    (c : PreparationTrace.GramCertificate a checks) (ρ : Matrix P P ℂ)
    (hρ : ∀ S ∈ checks, S * ρ = ρ) : gram a * ρ = ρ := by
  have hp := PreparationTrace.projector_fixed checks ρ hρ
  rw [← hp, ← Matrix.mul_assoc, c.equation, hp]

theorem gram_projector_commutes (a : Kraus P L) (physical : Matrix P P ℂ)
    (logical : Matrix L L ℂ)
    (left : ∀ i, a.operator i * physical = logical * a.operator i)
    (right : ∀ i, physical * (a.operator i).conjTranspose =
      (a.operator i).conjTranspose * logical) (outcome : Bool) :
    gram a * projHalf physical outcome = projHalf physical outcome * gram a := by
  have h := gram_commutes a physical logical left right
  simp only [projHalf, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul]
  rw [h]

theorem measurement_gram_fixed (a : Kraus P L) (physical : Matrix P P ℂ)
    (logical : Matrix L L ℂ)
    (left : ∀ i, a.operator i * physical = logical * a.operator i)
    (right : ∀ i, physical * (a.operator i).conjTranspose =
      (a.operator i).conjTranspose * logical) (ρ : Matrix P P ℂ)
    (hρ : gram a * ρ = ρ) (outcome : Bool) :
    gram a * (projHalf physical outcome * ρ * projHalf physical outcome) =
      projHalf physical outcome * ρ * projHalf physical outcome := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    gram_projector_commutes a physical logical left right outcome,
    Matrix.mul_assoc (projHalf physical outcome) (gram a) ρ, hρ]

variable {code : CodeBlock} {width logicalWidth dataCapacity : Nat} {place : Placement}
  {inventory : List GroundFactor} {ports : Ports}
  {observation : Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth))}

/-- A readout selects a canonical logical wire, X or Z, and one of its two outcomes. -/
structure Readout (logicalWidth : Nat) where
  wire : Fin logicalWidth
  kind : PKind
  supported : kind = .x ∨ kind = .z
  outcome : Bool

noncomputable def logicalRead (readout : Readout logicalWidth) (ρ : Density logicalWidth) :=
  projHalf (PreparationOutput.canonical logicalWidth readout.wire readout.kind) readout.outcome *
    ρ * projHalf (PreparationOutput.canonical logicalWidth readout.wire readout.kind)
      readout.outcome

noncomputable def physicalRead (code : CodeBlock) (width dataCapacity : Nat) (place : Placement)
    (ports : Ports) (readout : Readout logicalWidth) (ρ : Density width) : Density width :=
  match PreparationOutput.resolve code dataCapacity ports readout.wire.val with
  | none => 0
  | some port =>
      projHalf (PreparationOutput.physical code width place port readout.kind) readout.outcome *
        ρ * projHalf (PreparationOutput.physical code width place port readout.kind) readout.outcome

theorem readout_correct
    (c : PreparationOutput.Certificate code width logicalWidth dataCapacity place inventory
      ports observation) (readout : Readout logicalWidth) (ρ : Density width)
    (hρ : gram observation * ρ = ρ) :
    observation.run (physicalRead code width dataCapacity place ports readout ρ) =
        logicalRead readout (observation.run ρ) ∧
      gram observation * physicalRead code width dataCapacity place ports readout ρ =
        physicalRead code width dataCapacity place ports readout ρ := by
  obtain ⟨port, hp, _⟩ := c.resolved readout.wire
  simp only [physicalRead, hp, logicalRead]
  exact ⟨c.measurement readout.wire port hp readout.kind readout.supported ρ readout.outcome,
    measurement_gram_fixed observation _ _
      (fun i ↦ (c.action readout.wire port hp readout.kind readout.supported i).1)
      (fun i ↦ (c.action readout.wire port hp readout.kind readout.supported i).2)
      ρ hρ readout.outcome⟩

/-- Every finite sequence of actual output readouts has the canonical logical branch weight.
The sequence can read several wires and can use noncommuting X/Z choices on one wire. -/
theorem readouts_correct
    (c : PreparationOutput.Certificate code width logicalWidth dataCapacity place inventory
      ports observation) (readouts : List (Readout logicalWidth)) (ρ : Density width)
    (hρ : gram observation * ρ = ρ) :
    observation.run (readouts.foldl
      (fun state readout ↦ physicalRead code width dataCapacity place ports readout state) ρ) =
        readouts.foldl (fun state readout ↦ logicalRead readout state) (observation.run ρ) ∧
      Matrix.trace (readouts.foldl
        (fun state readout ↦ physicalRead code width dataCapacity place ports readout state) ρ) =
        Matrix.trace (readouts.foldl
          (fun state readout ↦ logicalRead readout state) (observation.run ρ)) := by
  have aux : ∀ (reads : List (Readout logicalWidth)) (σ : Density width),
      gram observation * σ = σ →
      observation.run (reads.foldl
        (fun state readout ↦ physicalRead code width dataCapacity place ports readout state) σ) =
          reads.foldl (fun state readout ↦ logicalRead readout state) (observation.run σ) ∧
        gram observation * reads.foldl
          (fun state readout ↦ physicalRead code width dataCapacity place ports readout state) σ =
          reads.foldl (fun state readout ↦
            physicalRead code width dataCapacity place ports readout state) σ := by
    intro reads
    induction reads with
    | nil => intro σ hσ; exact ⟨rfl, hσ⟩
    | cons readout rest ih =>
        intro σ hσ
        obtain ⟨hstep, hfixed⟩ := readout_correct c readout σ hσ
        obtain ⟨hrun, hrest⟩ := ih _ hfixed
        exact ⟨hrun.trans (congrArg (List.foldl (fun state readout ↦ logicalRead readout state)
          · rest) hstep), hrest⟩
  obtain ⟨hrun, hfixed⟩ := aux readouts ρ hρ
  refine ⟨hrun, ?_⟩
  rw [← hrun, PreparationTrace.run_trace, hfixed]

theorem codespace_readouts_correct
    (c : PreparationOutput.Certificate code width logicalWidth dataCapacity place inventory
      ports observation)
    (trace : PreparationTrace.GramCertificate observation
      (AddressedExecution.checks code width place inventory))
    (readouts : List (Readout logicalWidth)) (ρ : Density width)
    (hρ : AddressedExecution.GlobalSpace code width place inventory ρ) :
    Matrix.trace (readouts.foldl
      (fun state readout ↦ physicalRead code width dataCapacity place ports readout state) ρ) =
      Matrix.trace (readouts.foldl
        (fun state readout ↦ logicalRead readout state) (observation.run ρ)) :=
  (readouts_correct c readouts ρ
    (gram_fixed observation _ trace ρ (fun S hS ↦ (hρ S hS).1))).2

/-- The complete actual compilation supplies the readout invariant itself. This conclusion
compares the actual target's final virtual ports with canonical source output readouts. -/
theorem execution_readouts_correct
    {source : FormalRV.QParamQEC.Syntax.SourceFile} {target : FormalRV.QParamQEC.Syntax.File}
    {environment : TranslationValidation.Environment} {loopBudget callFuel syntaxBudget : Nat}
    (c : CheckedPreparationExecution.Certificate source target environment width place inventory
      loopBudget callFuel syntaxBudget)
    (services : PreparationExecution.DeliveryModel (Fin (2 ^ width)))
    (observations : Ports → Kraus (Fin (2 ^ width)) (Fin (2 ^ logicalWidth)))
    (e : CanonicalPreparationExecution.Evidence c dataCapacity logicalWidth services observations)
    (initial : FormalRV.QParamPPM.CReg → Nat → Bool)
    (outcomes : TargetExecution.Pair → Bool) (ρ : Density logicalWidth)
    (readouts : List (Readout logicalWidth)) :
    ∃ outputs,
      TargetExecution.denote
        (TargetExecution.densityLeaf (AddressedExecution.model width place) c.code
          (PreparationExecution.delivery services))
        target.gadgets syntaxBudget callFuel (CheckedExecution.targetContext environment)
        target.body
        { quantum := EncodingIsometry.encodeDensity e.physical.encoding.matrix ρ
          outcomes := outcomes } = .ok outputs ∧
      FormalRV.QParamPPM.Instrument.eval (CanonicalPreparation.sourceLeaf dataCapacity logicalWidth)
        source.gadgets callFuel (CheckedExecution.sourceContext environment) c.body
        { quantum := ρ, records := initial } =
          .ok (outputs.map (ObservedPreparationExecution.observeState
            (observations c.after.ports) c.after.records initial)) ∧
      ∀ state ∈ outputs,
        Matrix.trace (readouts.foldl
          (fun density readout ↦ physicalRead c.code width dataCapacity place c.after.ports
            readout density) state.quantum) =
          Matrix.trace (readouts.foldl
            (fun density readout ↦ logicalRead readout density)
              ((observations c.after.ports).run state.quantum)) := by
  obtain ⟨_, _, _, outputs, ht, hs, hcode, _⟩ :=
    e.correct c services observations initial outcomes ρ
  refine ⟨outputs, ht, hs, ?_⟩
  intro state hstate
  exact codespace_readouts_correct e.output e.physical.finalObservation readouts state.quantum
    (hcode state hstate)

#verify_clean gram_commutes
#verify_clean gram_fixed
#verify_clean gram_projector_commutes
#verify_clean measurement_gram_fixed
#verify_clean readout_correct
#verify_clean readouts_correct
#verify_clean codespace_readouts_correct
#verify_clean execution_readouts_correct

end FormalRV.Compile.PreparationReadout
