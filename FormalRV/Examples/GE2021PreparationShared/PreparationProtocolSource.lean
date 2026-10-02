import FormalRV.Examples.GE2021PreparationShared.PreparationProtocol

/-! Bind the compositional protocol proof to the parsed nested loop. Calls use the proved
callee expansion; loop bounds and binder scopes are checked without unrolling any loop. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationProtocolSource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open PreparationProtocol
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem round_source (globals : Bindings) (active : List String) (batch round : Nat)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets globals (PreparationLoop.locals batch round) active
      (1073400 * batch + 353800 * round) PreparationLoop.callSite (roundOps globals batch round) := by
  rw [PreparationLoop.call_structure]
  exact .call (gadget := Input.ancilla) fresh (by rfl) (by rfl)
    (PlacementTemplate.source globals 0 ((batch*3+round)*728+729)
      ((batch*3+round)*728) (PreparationLoop.epoch batch round) ("surfaceRoundLogicalAncilla" :: active))

theorem rounds_source (globals : Bindings) (active : List String) (batch : Nat)
    (legal : batch < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets globals [("rv_maint_decode", batch)] active (1073400 * batch)
      (.forRange "rv_maint_round" (.lit 0) PreparationLoop.rounds ⟨.lit 353800, .ns⟩
        PreparationLoop.callSite) (rounds globals batch 3) := by
  have count : PreparationLoop.rounds.eval (envOf ([("rv_maint_decode", batch)] ++ globals)) = 3 :=
    PreparationLoop.trip_count _ legal
  have saved := SourceLoopFamily.source (gadgets := Input.program.gadgets) (globals := globals)
    (locals := [("rv_maint_decode", batch)]) (active := active) (offset := 1073400 * batch)
    (binder := "rv_maint_round") (lo := .lit 0) (hi := PreparationLoop.rounds)
    (period := ⟨.lit 353800, .ns⟩) (body := PreparationLoop.callSite)
    (roundOps globals batch) (by rfl) (by
      intro i _
      simpa only [nexpr_eval, Nat.zero_add, Time.toNs, Nat.mul_comm i 353800]
        using round_source globals active batch i fresh)
  simpa only [count, nexpr_eval, Nat.sub_zero] using saved

theorem batch_source (globals : Bindings) (active : List String) (batch : Nat)
    (legal : batch < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets globals [("rv_maint_decode", batch)] active (1073400 * batch)
      PreparationLoop.batch (batchOps globals batch) :=
  .seq (rounds_source globals active batch legal fresh) (.op (by rfl))

def operations (globals : Bindings) := PublicRecordIterations.operations (batchOps globals) 9

theorem source (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Expands Input.program.gadgets globals [] active 0 PreparationLoop.loop (operations globals) := by
  rw [PreparationLoop.source_structure]
  apply SourceLoopFamily.source (batchOps globals) (by rfl)
  intro i legal
  change i < 9 at legal
  simpa only [nexpr_eval, Nat.zero_add, Time.toNs, Nat.mul_comm i 1073400]
    using batch_source globals active i legal fresh

theorem protocol (globals : Bindings) :
    ∃ after, Protocol.run Input.timing (envOf globals) (operations globals)
      ⟨[], [], 1735720⟩ = some after ∧
      PublicRecordIterations.Ready (keys 0 19656) 11396320 after ∧ Protocol.complete after = true := by
  obtain ⟨after, ran, post, complete⟩ := PublicRecordIterations.closed_iterations Input.timing
    (envOf globals) 9 (fun i ↦ keys (2184*i) 2184) (batchOps globals)
    (fun i ↦ PreparationLoop.epoch i 0) (batch_run globals)
    (by intro i _; simp [batchOps])
    (by intro i _; dsimp [PreparationLoop.epoch]; omega)
    (by
      intro i j later _ key left right
      obtain ⟨a, ha, ea⟩ := List.mem_map.mp left
      obtain ⟨b, hb, eb⟩ := List.mem_map.mp right
      have ha := List.mem_range.mp ha
      have hb := List.mem_range.mp hb
      have same := congrArg Prod.snd (ea.trans eb.symm)
      omega)
  have range : (List.range 9).flatMap (fun i ↦ keys (2184*i) 2184) = keys 0 19656 := by
    simpa only [keys, Nat.zero_add] using PublicRecordIterations.ranges CReg.syndrome 0 2184 9
  rw [range] at post
  exact ⟨after, ran, post, complete⟩

theorem ssa (globals : Bindings) :
    (ProtocolSSA.writes (envOf globals) (operations globals)).Nodup := by
  obtain ⟨after, ran, _, _⟩ := protocol globals
  exact ProtocolSSA.all_writes_unique ran (List.nodup_nil)

#verify_clean round_source
#verify_clean rounds_source
#verify_clean batch_source
#verify_clean source
#verify_clean protocol
#verify_clean ssa
end FormalRV.Examples.GE2021PreparationShared.PreparationProtocolSource
