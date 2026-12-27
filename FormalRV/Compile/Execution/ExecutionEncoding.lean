import FormalRV.Compile.Code.ExactCodeEncoder
import FormalRV.Compile.Execution.EncodingSimulation

/-!
# Exact encoding checks for an addressed execution

This module checks the encoding of an entire addressed execution exactly. The producer supplies only a finite
orbit table and a virtual logical placement (`Witness`). Gaussian-integer equations check all parent ranges
and the two sides of each source observable (`checkProduct`, `checkLeaf`, `checkSource`, `checkParents`,
each with a soundness theorem). These equations imply codespace membership and logical-to-physical execution
transport (`Certificate.isometry`, `Certificate.compatible`, `Certificate.codespace`); no intermediate
quantum state is assumed.
-/

namespace FormalRV.Compile.ExecutionEncoding

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open FormalRV.Framework.PauliSem
open TranslationValidation
open AddressedPauliMatrix
open SignedPauliMatrix
open ExactCodeEncoder
open EncodingIsometry
open ExecutionMatch

local notation "GI" => GaussianInt

structure Witness (physicalWidth logicalWidth : Nat) where
  orbitCount : Nat
  address : Fin orbitCount × Fin (2 ^ logicalWidth) → Fin (2 ^ physicalWidth)
  logicalBase : Address → Nat

def Witness.logicalWire (w : Witness physicalWidth logicalWidth) (f : GroundFactor) : Nat :=
  w.logicalBase (AddressedPauliMatrix.address f) + f.2.2.1

def exactFactor (code : CodeBlock) (width : Nat) (place : Placement) (f : GroundFactor) :=
  ((addressedFactor code width place f).map (exactSigned width)).getD 0

def exactProduct (code : CodeBlock) (width : Nat) (place : Placement) (fs : List GroundFactor) :=
  (fs.map (exactFactor code width place)).prod

def exactLogicalFactor (w : Witness physicalWidth logicalWidth) (f : GroundFactor) :=
  exactSigned logicalWidth (logicalWord logicalWidth f.2.2.2 (w.logicalWire f))

def exactLogicalProduct (w : Witness physicalWidth logicalWidth) (fs : List GroundFactor) :=
  (fs.map (exactLogicalFactor w)).prod

noncomputable def logicalModel (w : Witness physicalWidth logicalWidth) :
    OperatorModel (Fin (2 ^ logicalWidth)) where
  factor _ f := signedMatrix logicalWidth (logicalWord logicalWidth f.2.2.2 (w.logicalWire f))
  parentChecks _ _ := []

theorem exactFactor_correct (code : CodeBlock) (width : Nat) (place : Placement) (f : GroundFactor) :
    (exactFactor code width place f).map GaussianInt.toComplex =
      (AddressedExecution.model width place).factor code f := by
  cases hp : addressedFactor code width place f <;>
    simp [exactFactor, AddressedExecution.model, hp, exactSigned_correct]

theorem exactProduct_correct (code : CodeBlock) (width : Nat) (place : Placement)
    (fs : List GroundFactor) :
    (exactProduct code width place fs).map GaussianInt.toComplex =
      (AddressedExecution.model width place).product code fs := by
  simp only [OperatorModel.product, ← List.prod_eq_foldl]
  induction fs with
  | nil => simp [exactProduct, OperatorModel.product]
  | cons f fs ih =>
      simp only [exactProduct, List.map_cons, List.prod_cons, Matrix.map_mul]
      rw [exactFactor_correct]
      exact congrArg (_ * ·) ih

theorem exactLogicalProduct_correct (w : Witness physicalWidth logicalWidth) (code : CodeBlock)
    (fs : List GroundFactor) :
    (exactLogicalProduct w fs).map GaussianInt.toComplex = (logicalModel w).product code fs := by
  simp only [OperatorModel.product, ← List.prod_eq_foldl]
  induction fs with
  | nil => simp [exactLogicalProduct, OperatorModel.product]
  | cons f fs ih =>
      simp only [exactLogicalProduct, List.map_cons, List.prod_cons,
        Matrix.map_mul, exactLogicalFactor, exactSigned_correct]
      exact congrArg (_ * ·) ih

theorem map_adjoint {A B : Type*} (M : Matrix A B GI) :
    M.conjTranspose.map GaussianInt.toComplex = (M.map GaussianInt.toComplex).conjTranspose := by
  ext i j
  exact GaussianInt.toComplex_star _

def checkProduct (code : CodeBlock) (place : Placement) (w : Witness physicalWidth logicalWidth)
    (fs : List GroundFactor) : Bool :=
  decide ((∀ f ∈ fs, w.logicalWire f < logicalWidth) ∧
    exactProduct code physicalWidth place fs * exactOrbit w.address =
      exactOrbit w.address * exactLogicalProduct w fs ∧
    (exactOrbit w.address).conjTranspose * exactProduct code physicalWidth place fs =
      exactLogicalProduct w fs * (exactOrbit w.address).conjTranspose)

theorem checkProduct_sound (code : CodeBlock) (place : Placement)
    (w : Witness physicalWidth logicalWidth) (fs : List GroundFactor)
    (h : checkProduct code place w fs = true) :
    ((AddressedExecution.model physicalWidth place).product code fs * encoder w.address =
      encoder w.address * (logicalModel w).product code fs) ∧
    ((encoder w.address).conjTranspose * (AddressedExecution.model physicalWidth place).product code fs =
      (logicalModel w).product code fs * (encoder w.address).conjTranspose) := by
  simp only [checkProduct, decide_eq_true_eq] at h
  constructor
  · simpa only [exactProduct_correct, exactLogicalProduct_correct w code] using!
      exact_intertwines w.address _ _ h.2.1
  · have hc := congrArg (Matrix.map · GaussianInt.toComplex) h.2.2
    simp only [Matrix.map_mul, map_adjoint, exactOrbit_correct, exactProduct_correct,
      exactLogicalProduct_correct w code] at hc
    simpa only [encoder, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul] using!
      congrArg (fun M ↦ star (normalization (Fin w.orbitCount)) • M) hc

def leafFactors : QParamPPMAST → Option (List PFactorS)
  | .meas qubit _ => some (ordinaryFactors qubit)
  | .measP factors _ | .frameP factors | .ppmRot _ factors _ _ _ _ _ _ => some factors
  | _ => none

def checkLeaf (code : CodeBlock) (place : Placement) (w : Witness physicalWidth logicalWidth)
    (addressing : Addressing) (ctx : Instrument.Context) (program : QParamPPMAST) : Bool :=
  match (leafFactors program).bind (groundSource code addressing ctx) with
  | none => true
  | some fs => checkProduct code place w fs

theorem checkLeaf_sound (code : CodeBlock) (place : Placement) (w : Witness physicalWidth logicalWidth)
    (addressing : Addressing) (ctx : Instrument.Context) (program : QParamPPMAST)
    (h : checkLeaf code place w addressing ctx program = true) :
    EncodingSimulation.ProductCompatible (logicalModel w) (AddressedExecution.model physicalWidth place)
      code addressing (encoder w.address) ctx program := by
  change (match (leafFactors program).bind (groundSource code addressing ctx) with
    | none => True
    | some fs => _) 
  cases hf : (leafFactors program).bind (groundSource code addressing ctx) with
  | none => trivial
  | some fs => exact checkProduct_sound code place w fs (by simpa [checkLeaf, hf] using! h)

def checkSource (code : CodeBlock) (place : Placement) (w : Witness physicalWidth logicalWidth)
    (addressing : Addressing) : SourceExecution.Action → Bool
  | .skip | .error _ => true
  | .leaf ctx program => checkLeaf code place w addressing ctx program
  | .seq first second => checkSource code place w addressing first &&
      checkSource code place w addressing second
  | .guard _ _ body => checkSource code place w addressing body
  | .guardNot _ _ body => checkSource code place w addressing body

theorem checkSource_sound (code : CodeBlock) (place : Placement)
    (w : Witness physicalWidth logicalWidth) (addressing : Addressing) (action : SourceExecution.Action)
    (h : checkSource code place w addressing action = true) :
    EncodingSimulation.Compatible
      (EncodingSimulation.ProductCompatible (logicalModel w) (AddressedExecution.model physicalWidth place)
        code addressing (encoder w.address)) action := by
  induction action with
  | skip => trivial
  | error _ => trivial
  | leaf ctx program => exact checkLeaf_sound code place w addressing ctx program h
  | seq first second ihf ihs =>
      simp only [checkSource, Bool.and_eq_true] at h
      exact ⟨ihf h.1, ihs h.2⟩
  | guard _ _ body ih => exact ih h
  | guardNot _ _ body ih => exact ih h

def checkParents (code : CodeBlock) (place : Placement) (inventory : List GroundFactor)
    (w : Witness physicalWidth logicalWidth) : Bool :=
  (parentPaulis code physicalWidth place inventory).all fun p ↦ decide
    (exactSigned physicalWidth p * exactOrbit w.address = exactOrbit w.address ∧
      (exactOrbit w.address).conjTranspose * exactSigned physicalWidth p =
        (exactOrbit w.address).conjTranspose)

theorem checkParents_sound (code : CodeBlock) (place : Placement) (inventory : List GroundFactor)
    (w : Witness physicalWidth logicalWidth) (h : checkParents code place inventory w = true)
    (ρ : Density logicalWidth) :
    AddressedExecution.GlobalSpace code physicalWidth place inventory (encodeDensity (encoder w.address) ρ) := by
  intro S hS
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
  have hlocal := List.all_eq_true.mp h p hp
  simp only [decide_eq_true_eq] at hlocal
  have hl := congrArg (Matrix.map · GaussianInt.toComplex) hlocal.1
  have hr := congrArg (Matrix.map · GaussianInt.toComplex) hlocal.2
  simp only [Matrix.map_mul, exactSigned_correct, exactOrbit_correct] at hl
  simp only [Matrix.map_mul, map_adjoint, exactSigned_correct, exactOrbit_correct] at hr
  have hleft : signedMatrix physicalWidth p * encoder w.address = encoder w.address := by
    simpa only [encoder, Matrix.mul_smul] using!
      congrArg (fun M ↦ normalization (Fin w.orbitCount) • M) hl
  have hright : (encoder w.address).conjTranspose * signedMatrix physicalWidth p =
      (encoder w.address).conjTranspose := by
    simpa only [encoder, Matrix.conjTranspose_smul, Matrix.smul_mul] using!
      congrArg (fun M ↦ star (normalization (Fin w.orbitCount)) • M) hr
  constructor
  · exact encoded_fixed _ _ hleft ρ
  · simp only [encodeDensity, Matrix.mul_assoc, hright]

def check (code : CodeBlock) (place : Placement) (inventory : List GroundFactor)
    (addressing : Addressing) (action : SourceExecution.Action) (w : Witness physicalWidth logicalWidth) :
    Bool :=
  decide (0 < w.orbitCount ∧ Function.Injective w.address) &&
    layoutValid logicalWidth code.k (fun a i ↦ w.logicalBase a + i) inventory &&
    checkParents code place inventory w && checkSource code place w addressing action

structure Certificate (code : CodeBlock) (physicalWidth logicalWidth : Nat) (place : Placement)
    (inventory : List GroundFactor) (addressing : Addressing) (action : SourceExecution.Action) where
  witness : Witness physicalWidth logicalWidth
  accepted : check code place inventory addressing action witness = true

variable {code : CodeBlock}

noncomputable def Certificate.matrix (c : Certificate code physicalWidth logicalWidth place inventory addressing action) :=
  encoder c.witness.address

theorem Certificate.isometry (c : Certificate code physicalWidth logicalWidth place inventory addressing action) :
    c.matrix.conjTranspose * c.matrix = 1 := by
  have h := c.accepted
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  haveI : Nonempty (Fin c.witness.orbitCount) := ⟨⟨0, h.1.1.1.1⟩⟩
  exact encoder_isometry c.witness.address h.1.1.1.2

theorem Certificate.compatible (c : Certificate code physicalWidth logicalWidth place inventory addressing action) :
    EncodingSimulation.Compatible
      (EncodingSimulation.ProductCompatible (logicalModel c.witness)
        (AddressedExecution.model physicalWidth place) code addressing c.matrix) action := by
  have h := c.accepted
  simp only [check, Bool.and_eq_true] at h
  exact checkSource_sound code place c.witness addressing action h.2

theorem Certificate.codespace (c : Certificate code physicalWidth logicalWidth place inventory addressing action)
    (ρ : Density logicalWidth) : AddressedExecution.GlobalSpace code physicalWidth place inventory
      (encodeDensity c.matrix ρ) := by
  have h := c.accepted
  simp only [check, Bool.and_eq_true] at h
  exact checkParents_sound code place inventory c.witness h.1.2 ρ

#verify_clean exactFactor_correct
#verify_clean exactProduct_correct
#verify_clean exactLogicalProduct_correct
#verify_clean checkProduct_sound
#verify_clean checkLeaf_sound
#verify_clean checkSource_sound
#verify_clean checkParents_sound
#verify_clean Certificate.isometry
#verify_clean Certificate.compatible
#verify_clean Certificate.codespace

end FormalRV.Compile.ExecutionEncoding
