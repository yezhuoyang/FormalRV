import FormalRV.Compile.System.Physical.SystemGuardTransfers
import FormalRV.Compile.System.Protocol.SystemWrapperScope
import FormalRV.Compile.System.Physical.SystemPhysicalSuccess
import FormalRV.Compile.System.Physical.SystemDecode
import FormalRV.Examples.GuardOverlap.symbolic_slow_source
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Overlapping selector groups with a caller-dependent base and two machine profiles.
The source predicate theorem is symbolic; the printed resource bounds use witness b = 1. -/
namespace FormalRV.Examples.GuardOverlap.Certificate
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QEC.Parametric FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentTrace SystemInstrumentPaths
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_def input from "FormalRV/Examples/GuardOverlap/symbolic_slow.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GuardOverlap/symbolic_slow.sysprog"
sys_contract_fields specFields "spec" from "FormalRV/Examples/GuardOverlap/symbolic_slow.sysprog"

def env (b : Nat) : Environment := fun name ↦ if name = "b" then b else 0
def arena : SystemEncoder.Block 2 := ⟨.data, 0⟩
def groups : List RecordBand :=
  [⟨.var "b", .add (.var "b") (.lit 1), .c⟩,
    ⟨.add (.var "b") (.lit 1), .add (.var "b") (.lit 1), .c⟩]
def start : Time := ⟨.lit 6000, .ns⟩
def selectors : List SystemSelectors.Selector := match GuardOverlap.symbolic_slow.source with
  | .guard selected _ => selected
  | _ => []
def child : SysOp :=
  {kind := .decodeSyndrome (.lit 1), qubits := [], startAt := ⟨.lit 7800, .ns⟩,
    reads := [⟨.lit 3, .lit 3, .c⟩]}
def boundary : SysProg := match input.body with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ rest)))) => rest
  | _ => .skip

theorem boundary_shape : boundary =
    SystemGuardTransfers.before groups start (.guard groups (.op child)) := rfl

theorem source_groups (b : Nat) : SystemSelectors.expectedGroups (env b) none selectors =
    some [[(.c, b), (.c, b+1)], [(.c, b+1)]] := by
  simp [SystemSelectors.expectedGroups, selectors, GuardOverlap.symbolic_slow.source,
    SystemSelectors.sourceKeys, SystemSelectors.register, SystemSelectors.rangeKeys,
    nexpr_eval, env, List.range_succ]

theorem group_keys (b : Nat) : groups.map (Protocol.bandKeys (env b)) =
    [[(.c, b), (.c, b+1)], [(.c, b+1)]] := by
  have width : b+1+1-b = 2 := by omega
  simp [groups, Protocol.bandKeys, RecordBand.lenOf, nexpr_eval, env, width, List.range_succ]

theorem source_linked (b : Nat) : SystemSelectors.check (env b) none selectors groups = true := by
  apply beq_iff_eq.mpr
  rw [source_groups, group_keys]

theorem each_transfer_valid (b : Nat) : ∀ band ∈ groups,
    Protocol.bandsValid (env b) [band] = true := by
  have width : b+1+1-b = 2 := by omega
  intro band member
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    simp [Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
      nexpr_eval, env, width, List.range_succ]

theorem original_predicate (b offset : Nat) (calls : Calls (Matrix (Fin 16) (Fin 16) ℂ))
    (state : State (Matrix (Fin 16) (Fin 16) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls (env b) offset boundary state =
      if SystemSelectors.observed state.records [[(.c, b), (.c, b+1)], [(.c, b+1)]] then
        run (SystemPhysicalInstrument.leaf arena) calls (env b) offset (.op child) state
      else .ok [state] := by
  rw [boundary_shape]
  exact SystemGuardTransfers.source_guard arena (by decide +kernel) (env b) none selectors
    groups groups _ start (each_transfer_valid b) (source_linked b) (source_groups b)
    calls offset (.op child) state

theorem merged_transfer_invalid (b : Nat) : Protocol.bandsValid (env b) groups = false := by
  have width : b+1+1-b = 2 := by omega
  simp [Protocol.bandsValid, Protocol.recordKeys, groups, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, env, width, List.range_succ]

theorem child_source_linked (b : Nat) : SystemDecode.checkStatement arena (env b)
    (match GuardOverlap.symbolic_slow.source with
      | .guard _ (.stmt instruction) => instruction | _ => .release) child = true := rfl

theorem child_execution (b offset : Nat) (state : State (Matrix (Fin 16) (Fin 16) ℂ)) :
    SystemPhysicalInstrument.leaf arena (env b) offset child state = .ok [state] :=
  SystemDecode.checked_execution arena (env b) (.lit 1) .cRec ⟨.lit 3, .lit 4⟩ child
    (child_source_linked b) offset state

namespace SlowTaken
sys_certify_scheduled_resources from "FormalRV/Examples/GuardOverlap/symbolic_slow_taken.sysprog"
end SlowTaken
namespace SlowSkipped
sys_certify_scheduled_resources from "FormalRV/Examples/GuardOverlap/symbolic_slow_skipped.sysprog"
end SlowSkipped
namespace FastTaken
sys_certify_scheduled_resources from "FormalRV/Examples/GuardOverlap/literal_fast_taken.sysprog"
end FastTaken
namespace FastSkipped
sys_certify_scheduled_resources from "FormalRV/Examples/GuardOverlap/literal_fast_skipped.sysprog"
end FastSkipped

theorem hand_resources :
    TextResourceAudit.ScheduledMatches SlowTaken.certificate 4 11000 ∧
    TextResourceAudit.ScheduledMatches SlowSkipped.certificate 4 7800 ∧
    TextResourceAudit.ScheduledMatches FastTaken.certificate 4 6200 ∧
    TextResourceAudit.ScheduledMatches FastSkipped.certificate 4 4700 := by decide +kernel

theorem actual_selector_load :
    Laws.loadAt (MachineContract.weight FastSkipped.timing FastSkipped.program.env .classical)
      (MachineContract.traceWindows FastSkipped.timing FastSkipped.program.env FastSkipped.ops)
      4300 = 8 ∧
    Laws.loadAt (MachineContract.weight SlowSkipped.timing SlowSkipped.program.env .classical)
      (MachineContract.traceWindows SlowSkipped.timing SlowSkipped.program.env SlowSkipped.ops)
      6000 = 3 := by decide +kernel

theorem body_after_every_selector (op : SysOp)
    (member : op ∈ SystemGuardTransfers.operations groups start) :
    op.startAt.toNs input.env + opHoldNsAt SlowTaken.timing input.env op.kind ≤
      child.startAt.toNs input.env := by
  obtain ⟨band, _, rfl⟩ := List.mem_map.mp member
  change 6000 + 1800 ≤ 7800
  omega

def noCalls : CallLanguages := fun _ _ _ _ ↦ False
def raw : List SysOp := SystemWrapperScope.leaves input.body
def common : List SysOp := raw.take 7
def prefixEvents : List Event := common.map (fun op ↦ ⟨input.env, 0, op⟩)

theorem source_shape : input.body =
    common.foldr (fun op rest ↦ .seq (.op op) rest) (.guard groups (.op child)) := rfl

theorem source_paths (trace : List Event) : paths noCalls input.env 0 input.body trace ↔
    trace = prefixEvents ∨ trace = prefixEvents ++ [⟨input.env, 0, child⟩] := by
  rw [source_shape, SystemGuardTransfers.paths_ops]
  change (∃ tail, (tail = [] ∨ tail = [_]) ∧ trace = prefixEvents ++ tail) ↔ _
  simp only [or_and_right, exists_or, exists_eq_left, List.append_nil]

theorem prefix_reifies : Reifies prefixEvents SlowSkipped.ops :=
  reifies_map [("b", 1)] 0 common (by decide +kernel)

theorem taken_reifies : Reifies (prefixEvents ++ [⟨input.env, 0, child⟩]) SlowTaken.ops := by
  change Reifies _ (SlowSkipped.ops ++ [child])
  exact reifies_append prefix_reifies (.cons (bindings := [("b", 1)]) (by decide +kernel) .nil)

theorem path_bound (trace : List Event) (permitted : paths noCalls input.env 0 input.body trace) :
    ∃ ops, Reifies trace ops ∧ ∃ proof : VerifiedResources.Certificate SlowTaken.timing
      input.env SlowTaken.supply [] 4 (Materialize.asProgram ops), proof.ledger.peak ≤ 4 ∧
      TextResourceAudit.completionNs SlowTaken.timing input.env ops ≤ 11000 := by
  rcases (source_paths trace).mp permitted with rfl | rfl
  · exact ⟨SlowSkipped.ops, prefix_reifies, SlowSkipped.certificate.execution.region,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨SlowTaken.ops, taken_reifies, SlowTaken.certificate.execution.region,
      by decide +kernel, by decide +kernel⟩

theorem physical_success : SystemInstrumentSequence.Succeeds
    (execute (SystemPhysicalInstrument.leaf arena) [] [] 0 input.env 0 input.body) := by
  apply SystemInstrumentSuccess.execute_checked _ [] [] 0
    (fun env _ op ↦ (SystemPhysicalInstrument.read env arena op).isSome)
    (fun _ _ _ ↦ false)
  · exact SystemPhysicalSuccess.leaf_succeeds arena
  · intro _ _ _ impossible
    cases impossible
  · decide +kernel

theorem complete_program (state : State (Matrix (Fin 16) (Fin 16) ℂ)) :
    AuthoredResourceSpec.machineBinds machineFields input SlowTaken.timing SlowTaken.supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨4, 11000⟩ ∧
    ∃ outputs : List (State (Matrix (Fin 16) (Fin 16) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf arena)) [] [] 0 input.env 0 input.body
        (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
        ∃ proof : VerifiedResources.Certificate SlowTaken.timing input.env
          SlowTaken.supply [] 4 (Materialize.asProgram ops), proof.ledger.peak ≤ 4 ∧
          TextResourceAudit.completionNs SlowTaken.timing input.env ops ≤ 11000 := by
  obtain ⟨physical, success⟩ := physical_success state
  obtain ⟨outputs, traced, _⟩ := execution_success (SystemPhysicalInstrument.leaf arena)
    [] [] 0 input.env 0 input.body (attach [] state) physical success
  refine ⟨by decide +kernel, by decide +kernel, outputs, traced, ?_⟩
  intro next member
  exact path_bound _ (actual_path (SystemPhysicalInstrument.leaf arena)
    (fun name _ _ _ ↦ .error (.callFuel name)) noCalls
    (fun _ _ _ _ _ impossible ↦ by cases impossible)
    input.env 0 input.body state outputs traced next member)

#verify_clean boundary_shape
#verify_clean source_groups
#verify_clean group_keys
#verify_clean source_linked
#verify_clean each_transfer_valid
#verify_clean original_predicate
#verify_clean merged_transfer_invalid
#verify_clean child_source_linked
#verify_clean child_execution
#verify_clean hand_resources
#verify_clean actual_selector_load
#verify_clean body_after_every_selector
#verify_clean source_shape
#verify_clean source_paths
#verify_clean prefix_reifies
#verify_clean taken_reifies
#verify_clean path_bound
#verify_clean physical_success
#verify_clean complete_program
end FormalRV.Examples.GuardOverlap.Certificate
