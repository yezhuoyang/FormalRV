import FormalRV.Examples.GE2021PreparationShared.PreparationProtocolSource
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveOwnershipPrefix

/-! Whole-call exclusion for the actual nested maintenance source. Each call owns
its complete interval. The two loops use arithmetic on indices, not enumerated
footprints or expanded extraction bodies. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationOwnership
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open PreparationLoop (epoch)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

abbrev Box (globals locals : Bindings) (active : List String) (offset : Nat)
    (body : SysProg) (lower upper : Nat) :=
  BoundedOwnership.Block Input.timing Input.program.gadgets globals locals active offset body lower upper

def rounds (globals : Bindings) (active : List String) (batch : Nat)
    (legal : batch < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Box globals [("rv_maint_decode", batch)] active (1073400*batch)
      (.forRange "rv_maint_round" (.lit 0) PreparationLoop.rounds
        ⟨.lit 353800, .ns⟩ PreparationLoop.callSite) (epoch batch 0) (epoch batch 3) := by
  apply BoundedOwnership.loop 0 3 353800 _ _
    (fun i ↦ epoch batch i) (fun i ↦ epoch batch i + 353800) rfl
    (by simpa only [nexpr_eval, Nat.sub_zero] using
      PreparationLoop.trip_count (envOf ([("rv_maint_decode", batch)] ++ globals)) legal) rfl
  · intro i _
    simp only [Nat.zero_add, Nat.mul_comm i 353800]
    have source := PreparationProtocolSource.round_source globals active batch i fresh
    rw [PreparationLoop.call_structure] at source ⊢
    exact BoundedOwnership.primitiveCall (gadget := Input.ancilla) (by rfl) source
      (PrimitiveOwnershipPrefix.no_calls_of_flatten Input.source_flat)
  · intro i j earlier _; dsimp [epoch]; omega
  · intro i inside; dsimp [epoch]; constructor <;> omega

def batch (globals : Bindings) (active : List String) (i : Nat)
    (legal : i < 9) (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Box globals [("rv_maint_decode", i)] active (1073400*i)
      PreparationLoop.batch (epoch i 0) (epoch (i+1) 0) := by
  have start : 1073400*i + PreparationLoop.decoder.startAt.toNs
      (envOf ([("rv_maint_decode", i)] ++ globals)) = epoch i 3 :=
    PreparationProtocol.decoder_start globals i legal
  have finish : SourceCompletion.opEnd Input.timing globals [("rv_maint_decode", i)]
      (1073400*i) PreparationLoop.decoder = epoch (i+1) 0 := by
    change (PreparationProtocol.decoder globals i).startAt.toNs (envOf globals) + 12000 = _
    rw [PreparationProtocol.decoder_start globals i legal]
    dsimp [epoch]; omega
  have dec : Box globals [("rv_maint_decode", i)] active (1073400*i)
      (.op PreparationLoop.decoder) (epoch i 3) (epoch (i+1) 0) := by
    simpa only [start, finish] using
      (BoundedOwnership.operation (timing := Input.timing) (gadgets := Input.program.gadgets)
        (globals := globals) (locals := [("rv_maint_decode", i)])
        (active := active) (offset := 1073400*i) PreparationLoop.decoder)
  exact BoundedOwnership.widen
    (BoundedOwnership.sequence (rounds globals active i legal fresh) dec (Nat.le_refl _))
    _ _ (by dsimp [epoch]; omega) (by dsimp [epoch]; omega)

def maintenance (globals : Bindings) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    Box globals [] active 0 PreparationLoop.loop 1735720 11396320 := by
  rw [PreparationLoop.source_structure]
  apply BoundedOwnership.loop 0 9 1073400 _ _
    (fun i ↦ epoch i 0) (fun i ↦ epoch (i+1) 0) rfl rfl rfl
  · intro i legal
    simp only [Nat.zero_add, Nat.mul_comm i 1073400]
    exact batch globals active i legal fresh
  · intro i j earlier _; dsimp [epoch]; omega
  · intro i inside; dsimp [epoch]; constructor <;> omega

#verify_clean rounds
#verify_clean batch
#verify_clean maintenance
end FormalRV.Examples.GE2021PreparationShared.PreparationOwnership
