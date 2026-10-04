import FormalRV.Examples.CompilerExport.ArtifactFixtures
import FormalRV.Compile.Preparation.CanonicalPreparation
import FormalRV.Compile.Execution.GuardedExecutionSimulation
import FormalRV.Compile.Preparation.CheckedPreparationExecution

/-!
Concrete virtual layout for an actual OCaml-produced guarded preparation example.
Surface [[1,1,1]] uses one physical qubit per logical port. The two initially available
ancilla slots may contain arbitrary quantum input; preparation resets the selected slot.
The active layout is constant, while the reservation counter advances on both guard arms.
Fresh-block garbage is treated separately by PreparationRebindControls.
-/

namespace FormalRV.CompilerArtifactTests.GuardedQuantumModel

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax FormalRV.Compile
open PreparationExecution ObservedPreparationExecution
open TranslationValidation (GroundFactor)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev Density := Matrix (Fin 8) (Fin 8) ℂ
abbrev State := GuardedObservation.State Density

def code : CodeBlock := GuardedPreparation.target.codes[0]'(by decide)
def place : AddressedPauliMatrix.Placement := fun address wire ↦
  if address.1 = "LogicData" then address.2 + wire else 1 + address.2 + wire
def inventory : List GroundFactor :=
  [("LogicData", 0, 0, .z), ("LogicalAncilla", 0, 0, .z), ("LogicalAncilla", 1, 0, .z)]

def addressing : ExecutionMatch.Addressing where
  ancilla i := if i < 2 then some ("LogicalAncilla", i, 0) else none

def c0 : GuardedPreparationCursor.Cursor := { addressing := addressing }
def c1 : GuardedPreparationCursor.Cursor := { c0 with records := c0.records.bind .c 0 (0, 2) }
def c2 : GuardedPreparationCursor.Cursor := { c1 with reserved := 1 }
def c3 : GuardedPreparationCursor.Cursor := { c2 with reserved := 2 }
def c4 : GuardedPreparationCursor.Cursor := { c3 with records := c3.records.bind .c 1 (2, 4) }

def atCursor (cursor : GuardedPreparationCursor.Cursor) (state : State) : Prop :=
  state.cursor = cursor

noncomputable abbrev identityObservation : Kraus (Fin 8) (Fin 8) :=
  ⟨1, fun _ ↦ (1 : Matrix (Fin 8) (Fin 8) ℂ)⟩
noncomputable def observations : ExecutionMatch.Addressing → Kraus (Fin 8) (Fin 8) :=
  fun _ ↦ identityObservation

theorem identity_run (ρ : Density) : identityObservation.run ρ = ρ := by
  simp [Kraus.run]

theorem observed (initial : FormalRV.QParamPPM.CReg → Nat → Bool) (state : State) :
    GuardedObservation.observe observations initial state =
      ExecutionSimulation.observe state.cursor.records initial state.physical := by
  unfold GuardedObservation.observe observeState liftState observations
  rw [identity_run]

noncomputable abbrev y0 : LogicalCarrier (Fin 8) .yState :=
  ⟨4, CanonicalPreparation.partition 3 1 1 (by decide)⟩
noncomputable abbrev t1 : LogicalCarrier (Fin 8) .tState :=
  ⟨4, CanonicalPreparation.partition 3 2 1 (by decide)⟩

/-- Actual reachable services use exactly the canonical source partition and identity code
encoder. The unreachable cases merely make the semantic service function total. -/
noncomputable def services : DeliveryModel (Fin 8)
  | .tState, _, band => if band.1 = 1 then t1.carrier else
      ⟨4, 2, CanonicalPreparation.partition 3 1 1 (by decide), (1 : Matrix (Fin 2) (Fin 2) ℂ)⟩
  | .yState, _, band => if band.1 = 0 then y0.carrier else
      ⟨4, 2, CanonicalPreparation.partition 3 2 1 (by decide), (1 : Matrix (Fin 2) (Fin 2) ℂ)⟩
  | .cczState, _, _ =>
      ⟨1, 8, (finProdFinEquiv : Fin 1 × Fin 8 ≃ Fin 8).symm, (1 : Matrix (Fin 8) (Fin 8) ℂ)⟩

theorem source_y : CanonicalPreparation.carrier 1 3 .yState 0 = some y0 := rfl
theorem source_t : CanonicalPreparation.carrier 1 3 .tState 1 = some t1 := rfl
theorem delivered_y : services .yState "LogicalAncilla" (0, 1) = y0.carrier := rfl
theorem delivered_t : services .tState "LogicalAncilla" (1, 2) = t1.carrier := rfl

noncomputable def physicalLeaf : TargetExecution.Action → TargetExecution.Step Density :=
  TargetExecution.densityLeaf (AddressedExecution.model 3 place) code (delivery services)

def tree : GuardedTargetExecution.Action :=
  (GuardedTargetExecution.expand GuardedPreparation.target.gadgets 128 8
    (CheckedExecution.targetContext {}) GuardedPreparation.target.body.spine).toOption.getD .skip

def actions : List TargetExecution.Action := GuardedTargetExecution.atoms tree
def firstMeasurement : TargetExecution.Action := actions[0]'(by decide)
def lastMeasurement : TargetExecution.Action := actions[3]'(by decide)

def sourceBody : QParamPPMAST :=
  .app (.measP [⟨.lit 0, .z, .q⟩] ⟨.lit 0, .c⟩)
    (.app (.cond ⟨.lit 0, .c⟩ (.prepMagic .yState (.lit 0)))
      (.app (.prepMagic .tState (.lit 1))
        (.measP [⟨.lit 1, .z, .anc⟩] ⟨.lit 1, .c⟩)))

theorem source_body : GuardedPreparation.source.progBody = some sourceBody := by decide

theorem expanded : GuardedTargetExecution.expand GuardedPreparation.target.gadgets 128 8
    (CheckedExecution.targetContext {}) GuardedPreparation.target.body.spine = .ok tree := by
  rfl

theorem tree_shape : tree =
    .seq (.atom firstMeasurement)
      (.seq (.guard [(0, 2)] (.seq (.atom (.preparation .yState "LogicalAncilla" (0, 1))) .skip))
        (.seq (.atom (.preparation .tState "LogicalAncilla" (1, 2)))
          (.seq (.atom lastMeasurement) .skip))) := by rfl

/-- Physical leaf execution does not consult this source bookkeeping. -/
def nextCursor (action : TargetExecution.Action) (cursor : GuardedPreparationCursor.Cursor) :
    GuardedPreparationCursor.Cursor :=
  match action with
  | .measurement environment protocol =>
      let pair := ExecutionMatch.finalPair environment protocol
      { cursor with records := cursor.records.bind .c (if pair = (0, 2) then 0 else 1) pair }
  | .preparation species _ _ => { cursor with reserved := cursor.reserved + arity species }
  | _ => cursor

noncomputable def tracked (action : TargetExecution.Action) (state : State) : List State :=
  (physicalLeaf action state.physical).map fun physical ↦
    ⟨nextCursor action state.cursor, physical⟩

theorem tracked_erases (action : TargetExecution.Action) (state : State) :
    (tracked action state).map GuardedObservation.State.physical = physicalLeaf action state.physical := by
  simp [tracked, List.map_map, Function.comp_def]

theorem next_first : nextCursor firstMeasurement c0 = c1 := rfl
theorem next_y : nextCursor (.preparation .yState "LogicalAncilla" (0, 1)) c1 = c2 := rfl
theorem next_t : nextCursor (.preparation .tState "LogicalAncilla" (1, 2)) c2 = c3 := rfl
theorem next_last : nextCursor lastMeasurement c3 = c4 := rfl

theorem code_empty : code.stabs = [] := rfl
theorem global_space (ρ : Density) : AddressedExecution.GlobalSpace code 3 place inventory ρ := by
  simp [AddressedExecution.GlobalSpace, AddressedExecution.checks,
    AddressedPauliMatrix.parentPaulis, code_empty]

def rankWitness : CodeRankCertificate.Witness code where
  rank := 0
  basisIndex := Fin.elim0
  dual := Fin.elim0
  coefficients := fun _ ↦ Fin.elim0

theorem rank_checked : CodeRankCertificate.check code rankWitness = true := by decide

#verify_clean identity_run
#verify_clean observed
#verify_clean source_y
#verify_clean source_t
#verify_clean delivered_y
#verify_clean delivered_t
#verify_clean source_body
#verify_clean expanded
#verify_clean tree_shape
#verify_clean tracked_erases
#verify_clean global_space
#verify_clean rank_checked

end FormalRV.CompilerArtifactTests.GuardedQuantumModel
