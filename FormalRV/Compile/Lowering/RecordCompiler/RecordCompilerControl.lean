import FormalRV.Compile.Lowering.RecordCompiler.RecordCompilerCertificate

/-!
# Guard and embedding composition for recursive receipts

This module composes runtime guards and embeddings for recursive receipts: `guard` and `guardOutput` build the
guard receipt and its returned state, and `embed` the embedding receipt. Guard joins erase the flat record
cache (`erase`, `erase_valid`), while recursive history extensions preserve precisely the records visible on
each branch.
-/

namespace FormalRV.Compile.RecordCompilerControl

open FormalRV.QParamPPM
open RecordContextLowering (State Output)
open RecordCompilerCertificate (Receipt)
open GuardedPreparationCursor (Cursor)

def erase (state : ScopedSequenceRecords.State) : ScopedSequenceRecords.State :=
  ⟨⟨{ state.position.bindings with records := [] }, state.position.position⟩, ⟨[], rfl⟩⟩

theorem erase_valid
    (valid : ScopedSparseReplay.Invariant cfg offset above env ctx state cursor) :
    ScopedSparseReplay.Invariant cfg offset above env ctx (erase state) cursor :=
  ⟨valid.bound, ⟨valid.exact.scope, RecordFamilies.Tracks.empty _ _, rfl,
    valid.exact.family, valid.exact.data⟩⟩

def guardOutput (before : State)
    (result : RecursiveRecordGuard.Result scope before.records site) (body : Output) : Output :=
  ⟨⟨ScopedGuardReturn.close (erase before.core) (erase body.after.core),
    .seq before.records (.optional
      (RecursiveRecordExtension.since before.records body.after.records))⟩,
    [result.program body.instructions], body.nextName⟩

def guard (result : RecursiveRecordGuard.Result scope before.records site)
    (body : Receipt cfg scope offset above depth gadgets decls serial before source output) :
    Receipt cfg scope offset above depth gadgets decls serial before (.cond site source)
      (guardOutput before result output) where
  tree env := .seq (.guard [result.band.at env] (body.tree env)) .skip
  budget := body.budget + 2
  ports := ⟨_, rfl⟩
  ordered := body.ordered
  ready env ready fresh := by
    obtain ⟨_, shape⟩ := body.ports
    have allocated := body.ready env ready fresh
    exact PlacedControlReplay.guard_ready
      ⟨allocated.covered, allocated.separated, allocated.room⟩ shape fresh
  histories env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held
      names fuel := by
    obtain ⟨taken, replay, validAfter, floorsAfter, histories, ports⟩ := body.histories env ctx
      inputs nonempty valid floors tracked ready fresh data positive rounds held names fuel
    have bound : SparseReplay.ceiling (body.tree env) ≤
        ScopedSparseReplay.boundary env offset output.after.core := by
      rw [← SparseReplay.top_spine]
      exact replay.ceiling_bound nonempty (fun c member ↦ (validAfter c member).bound)
    let amount := fun c : Cursor ↦ SparseReplay.ceiling (body.tree env) - c.reserved
    have growth := body.ordered env
    obtain ⟨newer, portShape⟩ := body.ports
    refine ⟨taken ++ inputs.map (SparseReplay.advance amount), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [DynamicPreparationMatch.spine, List.append_nil, SourceComposition.expansion,
        SourceExecution.expandBody]
      rw [SourceComposition.expansion] at replay
      exact SparseReplay.Derivation.guard replay
        (fun c member ↦ result.lookup (valid c member) held (tracked c member))
    · intro c member
      rcases List.mem_append.mp member with member | member
      · exact ScopedSparseGuard.taken (erase_valid (validAfter c member)) portShape
          (newerRecords := []) rfl
      · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
        apply ScopedSparseGuard.skipped (after := erase output.after.core)
          (erase_valid (valid input inputMember)) _ growth.2.2.2
        have old : input.reserved ≤ ScopedSparseReplay.boundary env offset output.after.core :=
          (valid input inputMember).bound.trans growth.2.2.2
        dsimp [amount]
        change input.reserved + (SparseReplay.ceiling (body.tree env) - input.reserved) ≤
          ScopedSparseReplay.boundary env offset output.after.core
        omega
    · intro c member
      rcases List.mem_append.mp member with member | member
      · have active := floorsAfter c member
        exact ⟨active.recordCeiling, active.physicalFloor, active.recordFloor,
          active.syndromeFloor, active.names⟩
      · obtain ⟨input, inputMember, rfl⟩ := List.mem_map.mp member
        have widened := ScopedChoiceContext.resources_advance (floors input inputMember) growth
        exact ⟨widened.recordCeiling, widened.physicalFloor, widened.recordFloor,
          widened.syndromeFloor, widened.names⟩
    · intro c member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨initial, present, extension⟩ := histories c member
        exact ⟨initial, present, extension.taken⟩
      · obtain ⟨initial, present, rfl⟩ := List.mem_map.mp member
        exact ⟨initial, present, RecursiveRecordExtension.skipped env _ _ initial.records⟩
    · intro c member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨initial, present, family, delta⟩ := ports c member
        exact ⟨initial, present, family, ScopedPortHistory.taken delta⟩
      · obtain ⟨initial, present, rfl⟩ := List.mem_map.mp member
        exact ⟨initial, present, rfl, ScopedPortHistory.skipped env offset.logical above
          initial.family before.core output.after.core initial.addressing.ancilla⟩
  decoded env targetGadgets fuel := ⟨result.decoding env (body.decoding env targetGadgets fuel)⟩

def embed (indexed : SourceIndex.lower sourceOffset = some index)
    (body : Receipt (cfg.embedded index) scope offset above depth gadgets decls serial before source
      output) :
    Receipt cfg scope offset above depth gadgets decls serial before (.embed sourceOffset source)
      output where
  tree := body.tree
  budget := body.budget
  ports := body.ports
  ordered := body.ordered
  ready := body.ready
  histories env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held
      names fuel := by
    obtain ⟨after, replay, validAfter, floorsAfter, histories, ports⟩ :=
      body.histories env (ctx.embedded _) inputs nonempty
        (fun c member ↦ ⟨(valid c member).bound,
          ScopedEmbeddingContext.enter (valid c member).exact indexed⟩)
        (fun c member ↦ ScopedEmbeddingContext.resources_enter (floors c member) _)
        tracked ready fresh data positive rounds held names fuel
    obtain ⟨input, inputMember⟩ := List.exists_mem_of_ne_nil inputs nonempty
    refine ⟨after, ?_, ?_, ?_, histories, ports⟩
    · simpa only [SourceComposition.expansion, SourceExecution.expandBody] using! replay
    · intro c member
      exact ⟨(validAfter c member).bound,
        ScopedEmbeddingContext.leave (validAfter c member).exact
          (valid input inputMember).exact.scope.placement⟩
    · intro c member
      exact ScopedEmbeddingContext.resources_leave (floorsAfter c member)
  decoded := body.decoded

def headFirst
    (body : Receipt cfg scope offset above depth gadgets decls serial before
      (.forRange binder lo hi source) output) :
    Receipt cfg scope offset above depth gadgets decls serial before
      (.forRangeH binder lo hi source) output where
  tree := body.tree
  budget := body.budget
  ports := body.ports
  ordered := body.ordered
  ready := body.ready
  histories env ctx inputs nonempty valid floors tracked ready fresh data positive rounds held
      names fuel := by
    obtain ⟨after, replay, finalValid, finalFloors, histories, ports⟩ :=
      body.histories env ctx inputs
      nonempty valid floors tracked ready fresh data positive rounds held names fuel
    refine ⟨after, ?_, finalValid, finalFloors, histories, ports⟩
    simpa only [SourceComposition.expansion, SourceExecution.expandBody] using! replay
  decoded := body.decoded

#verify_clean erase_valid
#verify_clean guard
#verify_clean embed
#verify_clean headFirst

end FormalRV.Compile.RecordCompilerControl
