import FormalRV.Examples.GE2021Readout.CallerMaintenanceServices
import FormalRV.QParamSpecSys.SourceAssembly.BoundedOwnership

/-! Whole-call exclusion of active and idle extraction loops. Every extraction owns its
entire span; only local interval arithmetic is repeated at its caller. -/
namespace FormalRV.Examples.GE2021Readout.ExtractionOwnership
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open GE2021Round BoundedOwnership
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

abbrev Box (globals locals : Bindings) (active : List String) (epoch : Nat)
    (program : SysProg) (lower upper : Nat) :=
  BoundedOwnership.Block Input.timing Input.program.gadgets globals locals active epoch
    program lower upper

def active (globals locals : Bindings) (epoch : Nat) (stack : List String)
    (fresh : stack.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies ActiveExtractionSource.scope (locals ++ globals)) :
    Box globals locals stack epoch ActiveExtractionSource.loop (epoch+267840) (epoch+9820440) := by
  rw [ActiveExtractionSource.shape]
  apply BoundedOwnership.loop 0 27 353800 (epoch+267840) (epoch+9820440)
    (fun i ↦ epoch+i*353800+267840) (fun i ↦ epoch+i*353800+267840+353800)
    rfl rfl rfl
  · intro i _
    simp only [Nat.zero_add]
    exact BoundedOwnership.primitiveCall MaintenanceExpansion.found
      (ActiveExtractionSource.round_source globals locals epoch i stack fresh supplied)
      LeafInput.plain
  · intro i j earlier _; omega
  · intro i legal; constructor <;> omega

def rounds (globals locals : Bindings) (epoch j : Nat) (stack : List String)
    (fresh : stack.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals))
    (legal : j < 9) :
    Box globals (MaintenanceExpansion.batchLocals locals j) stack (epoch+j*1073400)
      MaintenanceSource.roundLoop (epoch+j*1073400+9820440) (epoch+j*1073400+10881840) := by
  change Box _ _ _ _ (.forRange "rv_maint_round" (.lit 0) MaintenanceSource.rounds
    ⟨.lit 353800, .ns⟩ MaintenanceSource.callSite) _ _
  apply BoundedOwnership.loop 0 3 353800 _ _
    (fun k ↦ epoch+j*1073400+k*353800+9820440)
    (fun k ↦ epoch+j*1073400+k*353800+9820440+353800) rfl
    (by simpa only [nexpr_eval, Nat.sub_zero] using
      MaintenanceExpansion.batch_count globals locals j legal) rfl
  · intro k _
    simp only [Nat.zero_add]
    rw [MaintenanceExpansion.call_shape]
    exact BoundedOwnership.primitiveCall MaintenanceExpansion.found
      (MaintenanceExpansion.round_source globals locals epoch j k stack fresh supplied)
      LeafInput.plain
  · intro i k earlier _; omega
  · intro i inside; constructor <;> omega

def batch (globals locals : Bindings) (epoch j : Nat) (stack : List String)
    (fresh : stack.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals))
    (legal : j < 9) :
    Box globals (MaintenanceExpansion.batchLocals locals j) stack (epoch+j*1073400)
      MaintenanceSource.batch (epoch+j*1073400+9820440) (epoch+j*1073400+10893840) := by
  have decoderStart := MaintenanceSource.decoder_start
    (envOf (MaintenanceExpansion.batchLocals locals j ++ globals))
    (by simpa only [MaintenanceExpansion.batchLocals, List.cons_append,
      ScopeBindings.value_here] using legal)
  have decoderEnd : SourceCompletion.opEnd Input.timing globals
      (MaintenanceExpansion.batchLocals locals j) (epoch+j*1073400) MaintenanceSource.decoder =
        epoch+j*1073400+10893840 := by
    simp only [SourceCompletion.opEnd, instantiateOp, Time.toNs, nexpr_eval, substOp,
      MaintenanceSource.decoder_kind, opHoldNsAt, opHoldNs]
    change epoch+j*1073400+MaintenanceSource.decoder.startAt.toNs
      (envOf (MaintenanceExpansion.batchLocals locals j ++ globals))+12000 = _
    rw [decoderStart]
  have dec : Box globals (MaintenanceExpansion.batchLocals locals j) stack (epoch+j*1073400)
      (.op MaintenanceSource.decoder) (epoch+j*1073400+10881840)
        (epoch+j*1073400+10893840) := by
    simpa only [decoderStart, decoderEnd] using
      (BoundedOwnership.operation (timing := Input.timing) (gadgets := Input.program.gadgets)
        (globals := globals) (locals := MaintenanceExpansion.batchLocals locals j)
        (active := stack) (offset := epoch+j*1073400) MaintenanceSource.decoder)
  exact BoundedOwnership.widen
    (BoundedOwnership.sequence (rounds globals locals epoch j stack fresh supplied legal) dec
      (Nat.le_refl _)) _ _ (by omega) (by omega)

def maintenance (globals locals : Bindings) (epoch : Nat) (stack : List String)
    (fresh : stack.contains "surfaceRound" = false)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals)) :
    Box globals locals stack epoch MaintenanceSource.loop (epoch+9820440) (epoch+19481040) := by
  rw [MaintenanceSource.loop_structure]
  apply BoundedOwnership.loop 0 9 1073400 _ _
    (fun j ↦ epoch+j*1073400+9820440) (fun j ↦ epoch+j*1073400+10893840) rfl rfl rfl
  · intro j legal
    simp only [Nat.zero_add]
    exact batch globals locals epoch j stack fresh supplied legal
  · intro i j earlier _; omega
  · intro i legal; constructor <;> omega

#verify_clean active
#verify_clean rounds
#verify_clean batch
#verify_clean maintenance
end FormalRV.Examples.GE2021Readout.ExtractionOwnership
