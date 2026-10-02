import FormalRV.Examples.GE2021PreparationShared.PreparationMemory
import FormalRV.Examples.GE2021PreparationShared.PreparationBounds

/-! Bind source layout, opaque memory, public service reservations and protocol completion
to the same maintenance loop. The prepared resident block is an explicit input; the theorem
does not assert that the preceding encoder or the entire GE2021 program has been admitted. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationAdmission
open FormalRV.System.SysProg QParamSpecSys Materialize MachineContract GadgetServices
open PreparationMemory
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem round_groups (globals : Bindings) (active : List String) (batch i : Nat)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (roundFamily globals active batch fresh i).groups = [PreparationServices.roundGroup globals batch i] := by
  have index : 0 + i = i := Nat.zero_add i
  have time : 1073400*batch+i*353800+1735720 = PreparationLoop.epoch batch i := by
    unfold PreparationLoop.epoch; omega
  change [(⟨PlacementContract.parent (1073400*batch+i*353800+1735720),
    PlacementTemplate.ops globals 0 ((batch*3+(0+i))*728+729) ((batch*3+(0+i))*728)
      (1073400*batch+i*353800+1735720), _⟩ : PreparationServices.Group globals)] = _
  simp only [index, time]
  rfl

theorem batch_groups (globals : Bindings) (active : List String) (batch : Nat)
    (legal : batch < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (batchBlock globals active batch fresh).groups = PreparationServices.children globals batch := by
  have count := PreparationLoop.trip_count (envOf ([("rv_maint_decode", batch)] ++ globals)) legal
  change (SourceLoopAssembly.collect (roundFamily globals active batch fresh)
    (List.range (PreparationLoop.rounds.eval (envOf ([("rv_maint_decode", batch)] ++ globals)) - 0))).groups ++
      [PreparationServices.decoderGroup globals batch] = _
  rw [count, Nat.sub_zero, SourceLoopAssembly.collect_groups]
  unfold PreparationServices.children
  apply congrArg (fun xs : List (PreparationServices.Group globals) ↦ xs ++ [PreparationServices.decoderGroup globals batch])
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro i _
  exact round_groups globals active batch i fresh

theorem exact_groups (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (block globals active fresh).groups = (List.range 9).flatMap (PreparationServices.children globals) := by
  change (SourceLoopAssembly.collect (outerFamily globals active fresh) (List.range 9)).groups = _
  rw [SourceLoopAssembly.collect_groups]
  apply List.flatMap_congr
  intro i member
  exact batch_groups globals active i (List.mem_range.mp member) fresh

theorem reserved (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) (supply : Supply)
    (room : ∀ axis, PlacementContract.profile.capacity axis ≤ capacity supply axis)
    (axis : Axis) (time : Nat) : load (block globals active fresh).groups axis time ≤ capacity supply axis := by
  rw [exact_groups]
  have nested (indices : List Nat) (legal : ∀ i ∈ indices, i < 9) :
      load (indices.flatMap (PreparationServices.children globals)) axis time ≤
        load (indices.map (PreparationServices.indexed globals)) axis time := by
    induction indices with
    | nil => exact Nat.le_refl _
    | cons i rest ih =>
      have inside := legal i List.mem_cons_self
      have localBound := SequentialServiceContract.reserved (PreparationServices.children globals i)
        (PreparationServices.parent i) (PreparationServices.ordered globals i inside)
        (PreparationServices.contained globals i inside) (PreparationServices.fits globals i inside) axis time
      rw [← PreparationServices.indexed_reservation globals i inside] at localBound
      simpa only [load, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        using Nat.add_le_add localBound (ih (fun j member ↦ legal j (List.mem_cons_of_mem _ member)))
  apply (nested (List.range 9) (fun _ member ↦ List.mem_range.mp member)).trans
  · apply sequential_load_bound _ (IterationResources.ordered_groups _ 9 ?_) axis time (capacity supply axis) ?_
    · intro i j earlier legal
      rw [PreparationServices.indexed_reservation globals i (by omega),
        PreparationServices.indexed_reservation globals j legal]
      dsimp [PreparationServices.parent, PreparationLoop.epoch]
      omega
    · intro group member
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
      rw [PreparationServices.indexed_reservation globals i (List.mem_range.mp hi)]
      exact room axis

theorem accepted (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) (supply : Supply)
    (room : ∀ axis, PlacementContract.profile.capacity axis ≤ capacity supply axis) :
    ReservationAdmission.fits (block globals active fresh).groups (capacity supply) = true := by
  apply List.all_eq_true.mpr
  intro anchor _
  apply List.all_eq_true.mpr
  intro axis _
  exact decide_eq_true (reserved globals active fresh supply room axis anchor.reservation.startNs)

/-- The current machine admits the actual caller reservations on every service axis. -/
theorem fixed_machine (globals : Bindings) :
    ReservationAdmission.fits (block globals [] (by rfl)).groups (capacity Input.supply) = true :=
  accepted globals [] (by rfl) Input.supply (by intro axis; cases axis <;> decide +kernel)

/-- One source-linked maintenance conclusion, with allocation and final release left at
their explicit caller boundaries. All constituent certificates use the canonical interpreters. -/
theorem maintenance (globals : Bindings) :
    Expands Input.program.gadgets globals [] [] 0 PreparationLoop.loop
      ((block globals [] (by rfl)).groups.flatMap CertifiedGroup.ops) ∧
    (certificate globals).final.peak ≤ 1358 ∧
    ((certificate globals).final.outside.live.map Lifetimes.Lease.key).Perm PreparationLoopMemory.resident ∧
    ReservationAdmission.fits (block globals [] (by rfl)).groups (capacity Input.supply) = true ∧
    ∃ after, Protocol.run Input.timing (envOf globals)
      ((block globals [] (by rfl)).groups.flatMap CertifiedGroup.ops) ⟨[], [], 1735720⟩ = some after ∧
      Protocol.complete after = true := by
  refine ⟨(block globals [] (by rfl)).layout.expands, peak globals, returned globals, fixed_machine globals, ?_⟩
  rw [exact_ops]
  obtain ⟨after, ran, _, complete⟩ := PreparationProtocolSource.protocol globals
  exact ⟨after, ran, complete⟩

#verify_clean round_groups
#verify_clean batch_groups
#verify_clean exact_groups
#verify_clean reserved
#verify_clean accepted
#verify_clean fixed_machine
#verify_clean maintenance
end FormalRV.Examples.GE2021PreparationShared.PreparationAdmission
