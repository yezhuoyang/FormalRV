import FormalRV.Examples.GE2021PreparationShared.PreparationServices
import FormalRV.Examples.GE2021PreparationShared.PreparationLoopMemory
import FormalRV.QParamSpecSys.CallLeases.ClosedCallMemoryDecoded
import FormalRV.QParamSpecSys.CallLeases.CallMemoryRuleAssembly
import FormalRV.QParamSpecSys.SourceAssembly.SourceLoopAssembly
import FormalRV.QParamSpecSys.SourceAssembly.SourceFamilyAssembly

/-! The actual mixed maintenance loop has a canonical source layout and memory execution.
Three opaque calls and one passive decoder compose as a batch. Caller lease order, readiness,
private release, and historical peaks survive each boundary; neither loop is unrolled. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationMemory
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open CallMemoryClosedFamily CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
open PreparationProtocol
open PreparationLoop (epoch)
open PreparationLoopMemory (resident resident_count resident_unique)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def summaries (batch round : Nat) := PlacementMemory.summary 0 ((batch*3+round)*728+729) (epoch batch round)

def actions (globals : Bindings) (batch : Nat) :=
  CallMemoryIterations.actions (CallMemoryClosedFamily.body (summaries batch)) 3 ++
    [.primitive (decoder globals batch)]

theorem scopes (batch round : Nat) : Scope resident (summaries batch round) := by
  apply PlacementMemory.scope
  · omega
  · intro key member
    have present := (PlacementMemory.borrowed_range 0 ((batch*3+round)*728+729)).mem_iff.mp member
    simpa only [Nat.zero_add] using present
  · intro key member _
    obtain ⟨j, present, rfl⟩ := List.mem_map.mp member
    have bound := List.mem_range.mp present
    change j < (batch*3+round)*728+729
    omega

theorem batch_rule (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    Rule Input.timing (envOf globals) (CallMemory.events (envOf globals) (actions globals batch))
      resident resident (epoch batch 0) (epoch (batch+1) 0) 1358 := by
  have localRule : CallMemoryRules.Triple Input.timing (envOf globals)
      (CallMemory.events (envOf globals) (actions globals batch))
      (Closed resident (epoch batch 0) 1358) (Closed resident (epoch (batch+1) 0) 1358) := by
    intro before incoming
    apply ClosedCallMemoryDecoded.from_caller Input.timing (envOf globals) (summaries batch) 3
      (decoder globals batch) incoming (scopes batch)
    · exact Nat.le_refl _
    · intro i; change epoch batch i < epoch batch i + 353800; omega
    · intro i j later
      change epoch batch i + 353800 ≤ epoch batch j
      unfold epoch; omega
    · intro i; change resident.length + 629 ≤ 1358; rw [resident_count]
    · intro i bound
      rw [decoder_start globals batch legal]
      change epoch batch i + 353800 ≤ epoch batch 3
      unfold epoch; omega
    · rw [ClosedCallMemoryCaller.readyAt_succ, decoder_start globals batch legal]
      change epoch batch 2 + 353800 ≤ epoch batch 3
      unfold epoch; omega
    · rw [decoder_start globals batch legal]
      unfold epoch; omega
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · rfl
    · change decide (0 < (12000 : Nat)) = true
      decide +kernel
  intro before incoming healthy
  obtain ⟨after, ran, post⟩ := CallMemoryPortTransport.triple localRule before incoming
  exact ⟨after, ran, post, run_coherent healthy ran⟩

noncomputable def roundFamily (globals : Bindings) (active : List String) (batch : Nat)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceLoopAssembly.BodyFamily (timing := Input.timing) (gadgets := Input.program.gadgets)
      (globals := globals) (fields := PlacementContract.fields globals) (extra := VerifiedResources.factoryDemand [])
      (locals := [("rv_maint_decode", batch)]) (active := active) (offset := 1073400*batch)
      (binder := "rv_maint_round") (first := 0) (step := 353800) (body := PreparationLoop.callSite) := by
  intro i
  let child := PlacementMemory.callBlock globals (PreparationLoop.locals batch (0+i)) active (1073400*batch+i*353800)
    (.lit 0) PreparationLoop.privateBase PreparationLoop.recordBase ⟨.lit 1735720, .ns⟩ fresh
    (by rfl) (PreparationLoop.borrowed_private_separate batch (0+i))
  exact ⟨child.groups, child.actions, by rw [PreparationLoop.call_structure]; exact child.layout, child.registry⟩

theorem round_actions (globals : Bindings) (active : List String) (batch i : Nat)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (roundFamily globals active batch fresh i).actions = [.call (summaries batch i)] := by
  change [CallMemory.Action.call (PlacementMemory.summary 0 ((batch*3+(0+i))*728+729)
    (1073400*batch+i*353800+1735720))] = _
  rw [Nat.zero_add, Nat.mul_comm i 353800]
  rfl

noncomputable def batchBlock (globals : Bindings) (active : List String) (batch : Nat)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceServices.Block Input.timing Input.program.gadgets globals (PlacementContract.fields globals)
      (VerifiedResources.factoryDemand []) [("rv_maint_decode", batch)] active (1073400*batch) PreparationLoop.batch :=
  SourceFamilyAssembly.sequence
    (SourceLoopAssembly.assemble (lo := .lit 0) (hi := PreparationLoop.rounds)
      (period := ⟨.lit 353800, .ns⟩) (by rfl) (roundFamily globals active batch fresh))
    ⟨[PreparationServices.decoderGroup globals batch], [.primitive (decoder globals batch)],
      .op (by rfl) rfl, .cons (.primitive _ _ rfl) .nil⟩

theorem batch_actions (globals : Bindings) (active : List String) (batch : Nat)
    (legal : batch < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (batchBlock globals active batch fresh).actions = actions globals batch := by
  have count := PreparationLoop.trip_count (envOf ([("rv_maint_decode", batch)] ++ globals)) legal
  change (SourceLoopAssembly.collect (roundFamily globals active batch fresh)
    (List.range (PreparationLoop.rounds.eval (envOf ([("rv_maint_decode", batch)] ++ globals)) - 0))).actions ++
      [.primitive (decoder globals batch)] = _
  rw [count, Nat.sub_zero, SourceLoopAssembly.collect_actions]
  unfold actions
  apply congrArg (fun xs : List CallMemory.Action ↦ xs ++ [CallMemory.Action.primitive (decoder globals batch)])
  apply List.flatMap_congr
  intro i _
  exact round_actions globals active batch i fresh

noncomputable def outerFamily (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceLoopAssembly.BodyFamily (timing := Input.timing) (gadgets := Input.program.gadgets)
      (globals := globals) (fields := PlacementContract.fields globals) (extra := VerifiedResources.factoryDemand [])
      (locals := []) (active := active) (offset := 0) (binder := "rv_maint_decode")
      (first := 0) (step := 1073400) (body := PreparationLoop.batch) := by
  intro i
  let child := batchBlock globals active i fresh
  exact ⟨child.groups, child.actions, by
    simpa only [Nat.zero_add, Nat.mul_comm i 1073400] using child.layout, child.registry⟩

noncomputable def block (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    SourceServices.Block Input.timing Input.program.gadgets globals (PlacementContract.fields globals)
      (VerifiedResources.factoryDemand []) [] active 0 PreparationLoop.loop := by
  rw [PreparationLoop.source_structure]
  exact SourceLoopAssembly.assemble (lo := .lit 0) (hi := .lit 9) (period := ⟨.lit 1073400, .ns⟩)
    (by rfl) (outerFamily globals active fresh)

theorem outer_actions (globals : Bindings) (active : List String) (i : Nat)
    (legal : i < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (outerFamily globals active fresh i).actions = actions globals i := by
  exact batch_actions globals active i legal fresh

theorem exact_actions (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (block globals active fresh).actions = CallMemoryIterations.actions (actions globals) 9 := by
  change (SourceLoopAssembly.collect (outerFamily globals active fresh) (List.range 9)).actions = _
  rw [SourceLoopAssembly.collect_actions]
  apply List.flatMap_congr
  intro i member
  exact outer_actions globals active i (List.mem_range.mp member) fresh

theorem exact_ops (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (block globals active fresh).groups.flatMap GadgetServices.CertifiedGroup.ops =
      PreparationProtocolSource.operations globals :=
  (block globals active fresh).layout.expands.unique (PreparationProtocolSource.source globals active fresh)

theorem from_caller (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Rule Input.timing (envOf globals) (CallMemory.events (envOf globals) (block globals active fresh).actions)
      resident resident 1735720 11396320 1358 := by
  rw [exact_actions]
  exact CallMemoryRuleAssembly.iterations (actions globals) (fun _ ↦ resident) (fun i ↦ epoch i 0) 1358 9
    (by intro i j order; dsimp [epoch]; omega)
    (by intro i _; rw [resident_count]; decide)
    (batch_rule globals)

/-- This certificate starts with an explicitly owned resident block. Its allocation is
still the prefix's obligation; the maintenance phase cannot silently allocate those inputs. -/
theorem execution (globals : Bindings) : ∃ after,
    CallMemory.run Input.timing (envOf globals)
      (CallMemory.events (envOf globals) (block globals [] (by rfl)).actions)
      (CallMemory.initial resident) = some after ∧
      Boundary resident 11396320 1358 after ∧ Coherent after :=
  from_caller globals [] (by rfl) _
    ((Boundary.of_closed (CallMemoryClosedFamily.initial_closed resident 1358
      (by rw [resident_count]; decide))).later (by decide)) (PrimitiveCallMemoryPorts.initial resident)

noncomputable def certificate (globals : Bindings) : CallMemory.Certificate Input.timing (envOf globals)
    (block globals [] (by rfl)).actions resident where
  final := (execution globals).choose
  executed := (execution globals).choose_spec.1
  uniqueInputs := resident_unique
  closed := (execution globals).choose_spec.2.1.closed.frames

theorem peak (globals : Bindings) : (certificate globals).final.peak ≤ 1358 :=
  (execution globals).choose_spec.2.1.closed.peak

theorem returned (globals : Bindings) :
    ((certificate globals).final.outside.live.map Lifetimes.Lease.key).Perm resident :=
  (execution globals).choose_spec.2.1.ports

#verify_clean scopes
#verify_clean batch_rule
#verify_clean round_actions
#verify_clean batch_actions
#verify_clean block
#verify_clean outer_actions
#verify_clean exact_actions
#verify_clean exact_ops
#verify_clean from_caller
#verify_clean execution
#verify_clean certificate
#verify_clean peak
#verify_clean returned
end FormalRV.Examples.GE2021PreparationShared.PreparationMemory
