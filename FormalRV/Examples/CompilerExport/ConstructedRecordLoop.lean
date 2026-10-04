import FormalRV.Compile.Lowering.Loops.CompiledLoopRecords
import FormalRV.Compile.Lowering.Loops.LoopBodySlots
import FormalRV.Examples.CompilerExport.LoopRecordReentry

/-! Construct all iterations of the actual MixedLoopRecords producer, including its imported
m binding and c overwrite barrier. No cursor history, body receipt or iteration invariant is
supplied. Allocation room is checked from the emitted symbolic slots for every trip count. -/
namespace FormalRV.CompilerExportTests.ConstructedRecordLoop

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (Prog)
open GuardedPreparationCursor (Cursor)
open MixedLoopRecords (cfg environment oldM oldC producerBody)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def imports : LocalLowering.State := { bindings := { records := [oldC, oldM] } }

def position : LocalLowering.State :=
  { physical := .add (.lit 6) (.mul (.sub (.var "i") (.lit 1)) (.lit 3))
    record := .add (.lit 4) (.mul (.sub (.var "i") (.lit 1)) (.lit 2))
    serial := 2 }

def start := CompiledLoopIterations.entry [] producerBody imports position

def attempt := RecursiveChoice.lower cfg start 0 producerBody

theorem accepted : attempt.toOption.isSome = true := by decide +kernel

def result := attempt.toOption.get accepted

theorem lowered : RecursiveChoice.lower cfg start 0 producerBody = .ok result := rfl

def bodyEnv (n i : Nat) := CompiledLoopIterations.environment (environment n) "i" 1 i

def bodyCtx (n i : Nat) := CheckedExecution.sourceContext (bodyEnv n i)

def actualLoop : Prog := (MixedLoopRecordsFixture.target.body.spine.find?
  (fun p ↦ match p with | .forRange name _ _ _ => name == "i" | _ => false)).getD
    (.stmt (.frame []))

def actualBody : Prog := match actualLoop with
  | .forRange _ _ _ body => body
  | _ => .stmt (.frame [])

theorem actual_loop_bounds : actualLoop =
    .forRange "i" (.lit 1) (.add (.var "n") (.lit 1)) actualBody := rfl

/-- The retained producer comes from the actual OCaml export, including surgery instructions. -/
theorem emitted_body :
    (result.output.program cfg).spine.flatMap (ArtifactSurface.program 0) =
      actualBody.spine.flatMap (ArtifactSurface.program 0) := by decide +kernel

theorem imports_free : LoopBinderContext.free "i" start.bindings = true := by decide +kernel

theorem preserves_m : SymbolicRecordLookup.resolve .m (.lit 0) start.bindings.records =
    .ok (some oldM.band) := rfl

theorem uncertain_c : SymbolicRecordLookup.resolve .c (.lit 3) start.bindings.records =
    .error () := rfl

theorem prefix_records (n : Nat) : RecordComposition.Tracks (bodyEnv n 0)
    imports.bindings.records LoopRecordReentry.after :=
  ((RecordComposition.Tracks.empty (bodyEnv n 0) ({} : Cursor)).write
    _ _ _ oldM true (by simp)).write
    _ _ _ oldC true (by simp)

theorem initial (n : Nat) : HierarchicalLowering.SparseInvariant cfg (bodyEnv n 0) (bodyCtx n 0)
    start LoopRecordReentry.after := by
  let raw : LocalLowering.State := { position with bindings := imports.bindings }
  have valid : HierarchicalLowering.SparseInvariant cfg (bodyEnv n 0) (bodyCtx n 0)
      raw LoopRecordReentry.after := by
    have empty := LoopRecordReentry.body_entry n 0
    refine ⟨Nat.le_refl 0, ?_⟩
    refine ⟨⟨⟨empty.bindings.scope.scalars, rfl, empty.bindings.scope.placement,
      empty.bindings.scope.ports⟩, prefix_records n, rfl⟩,
      empty.family, empty.dataFamily, ?_, ?_, ?_, ?_, empty.names⟩
    · intro pair member
      exact LoopRecordReentry.allocation_ceiling pair member
    · intro pair member; simp [bodyEnv, CompiledLoopIterations.environment,
        EnvironmentTransport.bind, environment] at member
    · intro pair member; simp [bodyEnv, CompiledLoopIterations.environment,
        EnvironmentTransport.bind, environment] at member
    · intro pair member; simp [bodyEnv, CompiledLoopIterations.environment,
        EnvironmentTransport.bind, environment] at member
  exact LoopReentryContext.initial cfg (bodyEnv n 0) (bodyCtx n 0)
    (LoopBodyReentry.effects [] producerBody) raw LoopRecordReentry.after valid

theorem conditions (n i : Nat) : result.output.Conditions cfg (bodyEnv n i)
    MixedLoopRecordsFixture.target.mergedDecls := by
  change ∀ item ∈
    [({ before := start, op := MixedLoopRecords.bodyOperation } : LocalLowering.Item)],
    LocalLowering.LocalConditions cfg (bodyEnv n i)
      MixedLoopRecordsFixture.target.mergedDecls item.op
  intro item member
  obtain rfl := List.mem_singleton.mp member
  refine ⟨by decide +kernel, by decide +kernel, List.pairwise_singleton _ _, ?_⟩
  intro factor member
  obtain rfl := List.mem_singleton.mp member
  change 0 < 1
  decide +kernel

theorem room (n i : Nat) : ReservationTraversal.Ordered
    (LocalLowering.bases (bodyEnv n i) result.after)
    (LocalLowering.bases (bodyEnv n (i + 1)) start) := by
  change (6 + (1 + i - 1) * 3 + 3 + 0 ≤ 6 + (1 + (i + 1) - 1) * 3) ∧
    (4 + (1 + i - 1) * 2 + 2 ≤ 4 + (1 + (i + 1) - 1) * 2) ∧ (0 ≤ 0) ∧ (0 ≤ 0)
  omega

/-- The caller's resource positions before the retained producer loop. -/
def allocationOrigin : LocalLowering.State :=
  { physical := .lit 6, record := .lit 4, serial := 2 }

theorem computed_start (env : TranslationValidation.Environment) :
    LocalLowering.bases env (LoopBodySlots.start MixedLoopRecords.compiled allocationOrigin) =
      LocalLowering.bases env start := by
  change (⟨env.eval (.add (.lit 6) (.mul (.sub (.var "i") (.lit 1)) (.lit 3))),
      env.eval (.add (.lit 4) (.mul (.sub (.var "i") (.lit 1)) (.lit 2))),
      env.eval (.add (.lit 0) (.mul (.sub (.var "i") (.lit 1)) (.lit 0))),
      env.eval (.add (.lit 0) (.mul (.sub (.var "i") (.lit 1)) (.lit 0)))⟩ :
        ReservationTraversal.Bases) = _
  simp [LocalLowering.bases, start, CompiledLoopIterations.entry, LoopReentryContext.entry,
    position, TranslationValidation.Environment.eval, nexpr_eval]

theorem computed_finish (env : TranslationValidation.Environment) :
    LocalLowering.bases env (LoopBodySlots.finish MixedLoopRecords.compiled allocationOrigin) =
      LocalLowering.bases env result.after := by
  change (⟨env.eval (.add (.add (.lit 6) (.mul (.sub (.var "i") (.lit 1)) (.lit 3)))
        (.add (.add (.lit 0) (.lit 3)) (.lit 0))),
      env.eval (.add (.add (.lit 4) (.mul (.sub (.var "i") (.lit 1)) (.lit 2)))
        (.add (.lit 0) (.lit 2))),
      env.eval (.add (.add (.lit 0) (.mul (.sub (.var "i") (.lit 1)) (.lit 0)))
        (.add (.lit 0) (.lit 0))),
      env.eval (.add (.add (.lit 0) (.mul (.sub (.var "i") (.lit 1)) (.lit 0)))
        (.lit 0))⟩ : ReservationTraversal.Bases) = _
  change _ = (⟨env.eval (.add (.add (.add (.lit 6)
      (.mul (.sub (.var "i") (.lit 1)) (.lit 3))) (.lit 3)) (.lit 0)),
    env.eval (.add (.add (.lit 4) (.mul (.sub (.var "i") (.lit 1)) (.lit 2))) (.lit 2)),
    env.eval (.add (.lit 0) (.lit 0)), env.eval (.lit 0)⟩ : ReservationTraversal.Bases)
  simp [TranslationValidation.Environment.eval, nexpr_eval, Nat.add_assoc]

/-- Use the computed envelope certificate, rather than a separately supplied room inequality. -/
theorem computed_room (n i : Nat) (inside : i < n) : ReservationTraversal.Ordered
    (LocalLowering.bases (bodyEnv n i) result.after)
    (LocalLowering.bases (bodyEnv n (i + 1)) start) := by
  have proof := LoopBodySlots.room MixedLoopRecords.compiled (environment n) allocationOrigin
    rfl ⟨rfl, rfl, rfl, rfl⟩ i
    (by change i < n + 1 - 1; omega)
  rw [computed_finish, computed_start] at proof
  exact proof

#verify_clean computed_start
#verify_clean computed_finish
#verify_clean computed_room
/-- Every parameter value has a constructed retained-loop replay, including n = 0. -/
theorem constructed (n fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation cfg.code MixedLoopRecordsFixture.target.mergedDecls
      [LoopRecordReentry.after]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (.forRange "i" (.lit 1) (.add (.var "n") (.lit 1)) producerBody))
      (DynamicPreparationMatch.spine (CompiledLoopSyntax.tree cfg (environment n) "i" (.lit 1)
        (.add (.var "n") (.lit 1)) result.output)) outputs ∧
    ∀ c ∈ outputs,
      HierarchicalLowering.SparseInvariant cfg (bodyEnv n n) (bodyCtx n n) start c := by
  have proof := CompiledLoopSyntax.correct cfg (environment n) "i" (.lit 1)
    (.add (.var "n") (.lit 1)) (.lit 1) (.add (.var "n") (.lit 1)) rfl rfl [] producerBody
    imports position 0 fuel MixedLoopRecordsFixture.target.mergedDecls result lowered imports_free
    rfl (by decide +kernel) (by decide +kernel) (fun i _ ↦ conditions n i)
    (fun i _ ↦ LoopRecordReentry.body_fresh n i)
    (fun i hi ↦ computed_room n i (by simpa using hi)) [LoopRecordReentry.after]
    (by simp) (by intro c member; obtain rfl := List.mem_singleton.mp member; exact initial n)
  simpa only [environment, TranslationValidation.Environment.eval, nexpr_eval, List.lookup,
    ↓reduceIte, Option.getD_some, Nat.add_sub_cancel] using proof

/-- The preserved m binding remains usable after every number of producer iterations. -/
theorem preserves_import (n fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation cfg.code MixedLoopRecordsFixture.target.mergedDecls
      [LoopRecordReentry.after]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (.forRange "i" (.lit 1) (.add (.var "n") (.lit 1)) producerBody))
      (DynamicPreparationMatch.spine (CompiledLoopSyntax.tree cfg (environment n) "i" (.lit 1)
        (.add (.var "n") (.lit 1)) result.output)) outputs ∧
    ∀ c ∈ outputs, c.records.lookup .m 0 = some (0, 2) := by
  obtain ⟨outputs, replay, valid⟩ := constructed n fuel
  exact ⟨outputs, replay, fun c member ↦
    (valid c member).exact.bindings.selector (bodyEnv n n) (bodyCtx n n) cfg.base start.bindings
      _ .m (.lit 0) oldM.band preserves_m⟩

def captured : SymbolicRecordLookup.Entry := { oldM with index := .var "i" }

theorem capture_refused : LoopBinderContext.recordFree "i" captured = false := rfl

theorem capture_changes_binding :
    ¬ RecordComposition.Tracks (bodyEnv 0 0) [captured] LoopRecordReentry.before := by
  intro tracked
  have selected := RecordComposition.selector (bodyEnv 0 0) [captured] LoopRecordReentry.before
    tracked .m (.var "i") captured.band rfl
  change none = some (0, 2) at selected
  cases selected

def returnedFamily := CompiledLoopRecords.family "i" (.lit 1)
  (.add (.var "n") (.lit 1)) start result.after

theorem prefix_family (n : Nat) : RecordFamilies.Tracks (environment n)
    [(.scalar oldC), (.scalar oldM)] LoopRecordReentry.after.records :=
  FamilyCompilerContext.scalar_records
    (((RecordComposition.Tracks.empty (environment n) ({} : Cursor)).write
      _ _ _ oldM true (by simp)).write _ _ _ oldC true (by simp))

/-- Record-family summaries now follow from accepted body lowering and the actual prefix. -/
theorem summarized (n fuel : Nat) : ∃ outputs,
    SparseReplay.Derivation cfg.code MixedLoopRecordsFixture.target.mergedDecls
      [LoopRecordReentry.after]
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext (environment n))
        (.forRange "i" (.lit 1) (.add (.var "n") (.lit 1)) producerBody))
      (DynamicPreparationMatch.spine (CompiledLoopSyntax.tree cfg (environment n) "i" (.lit 1)
        (.add (.var "n") (.lit 1)) result.output)) outputs ∧
    ∀ c ∈ outputs, RecordFamilies.Tracks (environment n)
      [.loop returnedFamily, .scalar oldC, .scalar oldM] c.records := by
  have proof := CompiledLoopRecords.correct cfg (environment n) "i" (.lit 1)
    (.add (.var "n") (.lit 1)) (.lit 1) (.add (.var "n") (.lit 1)) rfl rfl [] producerBody
    imports position 0 fuel MixedLoopRecordsFixture.target.mergedDecls result lowered imports_free
    rfl (by decide +kernel) (by decide +kernel) (fun i _ ↦ conditions n i)
    (fun i _ ↦ LoopRecordReentry.body_fresh n i)
    (fun i hi ↦ computed_room n i (by simpa using hi)) [LoopRecordReentry.after]
    (by simp) (by intro c member; obtain rfl := List.mem_singleton.mp member; exact initial n)
    [.scalar oldC, .scalar oldM]
    (by intro c member; obtain rfl := List.mem_singleton.mp member; exact prefix_family n)
  obtain ⟨outputs, replay, valid, tracked⟩ := proof
  exact ⟨outputs, replay, tracked⟩

#verify_clean accepted
#verify_clean lowered
#verify_clean actual_loop_bounds
#verify_clean emitted_body
#verify_clean imports_free
#verify_clean preserves_m
#verify_clean uncertain_c
#verify_clean prefix_records
#verify_clean initial
#verify_clean conditions
#verify_clean room
#verify_clean constructed
#verify_clean preserves_import
#verify_clean capture_refused
#verify_clean capture_changes_binding
#verify_clean prefix_family
#verify_clean summarized

end FormalRV.CompilerExportTests.ConstructedRecordLoop
