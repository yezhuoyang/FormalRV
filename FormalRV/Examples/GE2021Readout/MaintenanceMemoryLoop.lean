import FormalRV.Examples.GE2021Readout.MaintenanceMemory
import FormalRV.QParamSpecSys.CallMemory.ClosedCallMemoryLoop

/-! Compose the nine decoded maintenance batches from their local opaque-memory rule.
Neither extraction instructions nor intermediate allocation ledgers are evaluated here. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceMemoryLoop
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open CallMemoryClosedFamily CallMemoryIterations
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

def time (epoch j : Nat) := epoch+j*1073400+9820440

theorem projected (globals locals : Bindings) (epoch : Nat) :
    SourceActionProjection.actions globals (ReadoutMemoryPlan.calls globals) locals epoch
      MaintenanceSource.loop = actions (MaintenanceMemory.actions globals locals epoch) 9 := by
  change (List.range 9).flatMap (fun j ↦ SourceActionProjection.actions globals
    (ReadoutMemoryPlan.calls globals) (MaintenanceExpansion.batchLocals locals (0+j))
    (epoch+j*1073400) MaintenanceSource.batch) =
      (List.range 9).flatMap (MaintenanceMemory.actions globals locals epoch)
  simp only [Nat.zero_add]
  apply List.flatMap_congr
  intro j member
  exact MaintenanceMemory.projected_batch globals locals epoch j (List.mem_range.mp member)

theorem event_bounds (globals locals : Bindings) (epoch j base : Nat) (legal : j < 9)
    (event : CallMemory.Event)
    (member : event ∈ indexed base (MaintenanceMemory.actions globals locals epoch j)) :
    time epoch j ≤ event.time (envOf globals) ∧ event.time (envOf globals) < time epoch (j+1) := by
  obtain ⟨⟨action, id⟩, position, emitted⟩ := List.mem_flatMap.mp member
  have present := List.fst_mem_of_mem_zipIdx position
  change action ∈ _ ++ _ at present
  rcases List.mem_append.mp present with called | decoded
  · obtain ⟨k, inside, one⟩ := List.mem_flatMap.mp called
    have same : action = .call (MaintenanceMemory.summaries globals locals epoch j k) :=
      List.mem_singleton.mp one
    subst action
    have range := List.mem_range.mp inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at emitted
    rcases emitted with rfl | rfl <;>
      simp only [CallMemory.Event.time, MaintenanceMemory.summaries, ExtractionMemory.summary, time] <;>
      omega
  · have same : action = .primitive (MaintenanceMemory.decoder globals locals epoch j) :=
      List.mem_singleton.mp decoded
    subst action
    have sameEvent : event = .primitive (MaintenanceMemory.decoder globals locals epoch j) :=
      List.mem_singleton.mp emitted
    subst event
    rw [CallMemory.Event.time, MaintenanceMemory.decoder_start globals locals epoch j legal]
    dsimp only [time]
    omega

theorem next_time (epoch j : Nat) : time epoch (j+1) = epoch+j*1073400+10893840 :=
  (congrArg (fun t ↦ epoch+t+9820440) (Nat.succ_mul j 1073400)).trans
    ((congrArg (fun t ↦ t+9820440) (Nat.add_assoc epoch (j*1073400) 1073400).symm).trans
      ((Nat.add_assoc (epoch+j*1073400) 1073400 9820440).trans
        (congrArg (epoch+j*1073400+·) (show 1073400+9820440 = 10893840 by decide))))

theorem first_time (epoch : Nat) : time epoch 0 = epoch+9820440 :=
  congrArg (fun t ↦ t+9820440)
    ((congrArg (epoch+·) (Nat.zero_mul 1073400)).trans (Nat.add_zero epoch))

theorem final_time (epoch : Nat) : time epoch 9 = epoch+19481040 :=
  (Nat.add_assoc epoch (9*1073400) 9820440).trans
    (congrArg (epoch+·) (show 9*1073400+9820440 = 19481040 by decide))

theorem run_iterations (globals locals : Bindings) (epoch n : Nat) (legal : n ≤ 9)
    (width base count bound : Nat)
    (patch : MaintenanceNormalization.data (envOf (locals ++ globals))+729 ≤ width)
    (separate : base+count ≤ MaintenanceNormalization.ancilla (envOf (locals ++ globals)))
    (room : width+count+629 ≤ bound) :
    CallMemoryRules.Triple Input.timing (envOf globals)
      (CallMemory.events (envOf globals) (actions (MaintenanceMemory.actions globals locals epoch) n))
      (Closed (ExtractionLoopMemory.inputs width base count) (time epoch 0) bound)
      (Closed (ExtractionLoopMemory.inputs width base count) (time epoch n) bound) := by
  apply ClosedCallMemoryLoop.iterations (MaintenanceMemory.actions globals locals epoch)
    (fun _ ↦ ExtractionLoopMemory.inputs width base count) (time epoch) bound n
  · intro i j earlier inside a memberA b memberB
    have hi : i < 9 := by omega
    have hj : j < 9 := by omega
    have left := event_bounds globals locals epoch i _ hi a memberA
    have right := event_bounds globals locals epoch j _ hj b memberB
    apply Or.inl
    have between : time epoch (i+1) ≤ time epoch j := by dsimp only [time]; omega
    exact left.2.trans_le (between.trans right.1)
  · intro j inside before incoming
    have hj : j < 9 := by omega
    have result := MaintenanceMemory.from_caller globals locals epoch j hj width base count bound
      before incoming patch separate room
    exact (next_time epoch j).symm ▸ result

theorem from_caller (globals locals : Bindings) (epoch : Nat)
    (width base count bound : Nat) (before : CallMemory.State)
    (incoming : Closed (ExtractionLoopMemory.inputs width base count) (epoch+9820440) bound before)
    (patch : MaintenanceNormalization.data (envOf (locals ++ globals))+729 ≤ width)
    (separate : base+count ≤ MaintenanceNormalization.ancilla (envOf (locals ++ globals)))
    (room : width+count+629 ≤ bound) :
    ∃ after, CallMemory.run Input.timing (envOf globals)
      (CallMemory.events (envOf globals) (actions (MaintenanceMemory.actions globals locals epoch) 9))
      before = some after ∧
      Closed (ExtractionLoopMemory.inputs width base count) (epoch+19481040) bound after :=
  final_time epoch ▸ run_iterations globals locals epoch 9 (by decide) width base count bound
    patch separate room before ((first_time epoch).symm ▸ incoming)

noncomputable def block (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals)) :=
  SourceFamilyAssembly.assemble (ReadoutSourceLayout.family globals) MaintenanceSource.loop
    locals active epoch (by rfl)
    ⟨_, MaintenanceExpansion.source globals locals epoch active fresh supplied⟩

theorem actions_exact (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals)) :
    (block globals locals epoch active fresh supplied).actions =
      actions (MaintenanceMemory.actions globals locals epoch) 9 :=
  (SourceActionProjection.exact (ReadoutSourceLayout.family globals) (ReadoutMemoryPlan.calls globals)
    (ReadoutMemoryPlan.local_exact globals) MaintenanceSource.loop locals active epoch _ _).trans
      (projected globals locals epoch)

theorem from_source (globals locals : Bindings) (epoch : Nat) (active : List String)
    (fresh : active.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals))
    (width base count bound : Nat) (before : CallMemory.State)
    (incoming : Closed (ExtractionLoopMemory.inputs width base count) (epoch+9820440) bound before)
    (patch : MaintenanceNormalization.data (envOf (locals ++ globals))+729 ≤ width)
    (separate : base+count ≤ MaintenanceNormalization.ancilla (envOf (locals ++ globals)))
    (room : width+count+629 ≤ bound) :
    ∃ after, CallMemory.run Input.timing (envOf globals)
      (CallMemory.events (envOf globals) (block globals locals epoch active fresh supplied).actions)
      before = some after ∧
      Closed (ExtractionLoopMemory.inputs width base count) (epoch+19481040) bound after :=
  (actions_exact globals locals epoch active fresh supplied).symm ▸
    from_caller globals locals epoch width base count bound before incoming patch separate room

#verify_clean projected
#verify_clean event_bounds
#verify_clean next_time
#verify_clean first_time
#verify_clean final_time
#verify_clean run_iterations
#verify_clean from_caller
#verify_clean block
#verify_clean actions_exact
#verify_clean from_source
end FormalRV.Examples.GE2021Readout.MaintenanceMemoryLoop
