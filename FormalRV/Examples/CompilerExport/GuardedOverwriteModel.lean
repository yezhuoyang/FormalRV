import FormalRV.Examples.CompilerExport.ArtifactFixtures
import FormalRV.Examples.CompilerExport.PreparationCanonicalControls
import FormalRV.Compile.Execution.Guarded.GuardedExecutionSimulation

/-!
The actual compiler allocates two different physical blocks for the conditional overwrite.
Both branches reserve the second block. Only the taken branch observes it; the other block
is traced out. Existing finite reset and encoder diagrams are reused at their exact ports.
-/

namespace FormalRV.CompilerArtifactTests.GuardedOverwriteModel

open FormalRV.QParamPPM FormalRV.Compile
open PreparationExecution ObservedPreparationExecution

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev Density := Matrix (Fin 4) (Fin 4) ℂ
abbrev State := GuardedObservation.State Density
abbrev code := PreparationRebindControls.code
abbrev place := PreparationRebindControls.place
abbrev inventory := PreparationRebindControls.inventory
noncomputable abbrev services := PreparationRebindControls.services
abbrev ctx := CheckedExecution.sourceContext {}

def c0 : GuardedPreparationCursor.Cursor := {}
def c1 : GuardedPreparationCursor.Cursor := c0.prepare true .tState 0
def c2 : GuardedPreparationCursor.Cursor := c1.write true .c 0 (0, 2)
def finalCursor (taken : Bool) : GuardedPreparationCursor.Cursor := c2.prepare taken .yState 0
def atCursor (cursor : GuardedPreparationCursor.Cursor) (state : State) : Prop :=
  state.cursor = cursor
def finished (state : State) : Prop := ∃ taken, state.cursor = finalCursor taken

noncomputable def observations (addressing : ExecutionMatch.Addressing) : Kraus (Fin 4) (Fin 2) :=
  if addressing.ancilla 0 = some ("LogicalAncilla", 1, 0)
  then PreparationRebindControls.obsSecond else PreparationRebindControls.obsFirst

theorem initial_observation : observations c0.addressing = PreparationRebindControls.obsFirst := rfl
theorem first_observation : observations c1.addressing = PreparationRebindControls.obsFirst := rfl
theorem measured_observation : observations c2.addressing = PreparationRebindControls.obsFirst := rfl
theorem final_observation (taken : Bool) : observations (finalCursor taken).addressing =
    if taken then PreparationRebindControls.obsSecond else PreparationRebindControls.obsFirst := by
  cases taken <;> rfl

theorem final_reserved (taken : Bool) : (finalCursor taken).reserved = 2 := rfl
theorem final_port (taken : Bool) : (finalCursor taken).addressing.ancilla 0 =
    some ("LogicalAncilla", if taken then 1 else 0, 0) := by cases taken <;> rfl
theorem skipped_observation : observations (finalCursor false).addressing =
    observations c2.addressing := rfl

def sourceBody : QParamPPMAST :=
  .app (.prepMagic .tState (.lit 0))
    (.app (.measP [⟨.lit 0, .z, .anc⟩] ⟨.lit 0, .c⟩)
      (.cond ⟨.lit 0, .c⟩ (.prepMagic .yState (.lit 0))))

theorem source_body : GuardedOverwrite.source.progBody = some sourceBody := rfl
theorem code_declared : GuardedOverwrite.target.codes = [code] := rfl

def tree : GuardedTargetExecution.Action :=
  (GuardedTargetExecution.expand GuardedOverwrite.target.gadgets 128 8
    (CheckedExecution.targetContext {}) GuardedOverwrite.target.body.spine).toOption.getD .skip
def measurement : TargetExecution.Action :=
  (GuardedTargetExecution.atoms tree)[1]'(by decide)

theorem expanded : GuardedTargetExecution.expand GuardedOverwrite.target.gadgets 128 8
    (CheckedExecution.targetContext {}) GuardedOverwrite.target.body.spine = .ok tree := rfl
theorem tree_shape : tree =
    .seq (.atom (.preparation .tState "LogicalAncilla" (0, 1)))
      (.seq (.atom measurement)
        (.seq (.guard [(0, 2)] (.seq (.atom (.preparation .yState "LogicalAncilla" (1, 2)))
          .skip)) .skip)) := rfl

noncomputable def physicalLeaf : TargetExecution.Action → TargetExecution.Step Density :=
  TargetExecution.densityLeaf (AddressedExecution.model 2 place) code (delivery services)

def nextCursor (action : TargetExecution.Action) (cursor : GuardedPreparationCursor.Cursor) :
    GuardedPreparationCursor.Cursor :=
  match action with
  | .preparation species _ _ => cursor.prepare true species 0
  | .measurement environment protocol =>
      cursor.write true .c 0 (ExecutionMatch.finalPair environment protocol)
  | _ => cursor

noncomputable def tracked (action : TargetExecution.Action) (state : State) : List State :=
  (physicalLeaf action state.physical).map fun physical ↦
    ⟨nextCursor action state.cursor, physical⟩

theorem tracked_erases (action : TargetExecution.Action) (state : State) :
    (tracked action state).map GuardedObservation.State.physical = physicalLeaf action state.physical := by
  simp [tracked, List.map_map, Function.comp_def]

theorem next_first : nextCursor (.preparation .tState "LogicalAncilla" (0, 1)) c0 = c1 := rfl
theorem next_measurement : nextCursor measurement c1 = c2 := rfl
theorem next_overwrite : nextCursor (.preparation .yState "LogicalAncilla" (1, 2)) c2 =
    finalCursor true := rfl

theorem global_space (ρ : Density) : AddressedExecution.GlobalSpace code 2 place inventory ρ := by
  simp [AddressedExecution.GlobalSpace, AddressedExecution.checks,
    AddressedPauliMatrix.parentPaulis, PreparationRebindControls.code, RepeatPreparation.target]

theorem observations_trace (addressing : ExecutionMatch.Addressing) :
    PreparationTrace.TracePreserving (observations addressing) := by
  unfold observations
  split
  · exact PreparationPhysicalControls.obsSecond_trace
  · exact PreparationPhysicalControls.obsFirst_trace

noncomputable def first_layout : PreparationDeliveryLayout.Certificate code 2 place inventory
    .tState "LogicalAncilla" (0, 1) (services .tState "LogicalAncilla" (0, 1))
      PreparationDeliveryControls.surfaceEncoder := PreparationDeliveryControls.first
noncomputable def overwrite_layout : PreparationDeliveryLayout.Certificate code 2 place inventory
    .yState "LogicalAncilla" (1, 2) (services .yState "LogicalAncilla" (1, 2))
      PreparationDeliveryControls.surfaceEncoder := PreparationDeliveryControls.second

#verify_clean final_observation
#verify_clean final_reserved
#verify_clean final_port
#verify_clean skipped_observation
#verify_clean source_body
#verify_clean code_declared
#verify_clean expanded
#verify_clean tree_shape
#verify_clean tracked_erases
#verify_clean global_space
#verify_clean observations_trace
#verify_clean first_layout
#verify_clean overwrite_layout

end FormalRV.CompilerArtifactTests.GuardedOverwriteModel
