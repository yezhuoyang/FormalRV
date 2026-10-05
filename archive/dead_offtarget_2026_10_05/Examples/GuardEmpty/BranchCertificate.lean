import FormalRV.Examples.GuardEmpty.Certificate
import FormalRV.Compile.System.Physical.SystemPhysicalSuccess
import FormalRV.Compile.System.Protocol.SystemWrapperScope
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths
import FormalRV.QParamSpecSys.Instrument.SystemScheduleFloor

/-! The original retained guarded program, including its symbolic optional read, is linked
to the canonical path certificates. Actual successful execution is proved for every input
matrix; the conclusion includes the authored machine and the printed program bound. -/
namespace FormalRV.Examples.GuardEmpty.BranchCertificate

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentTrace SystemInstrumentPaths
open Certificate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_contract_fields machineFields "machine" from "FormalRV/Examples/GuardEmpty/n.sysprog"
sys_contract_fields specFields "spec" from "FormalRV/Examples/GuardEmpty/n.sysprog"

def noCalls : CallLanguages := fun _ _ _ _ ↦ False
def raw : List SysOp := SystemWrapperScope.leaves input.body
def initialEvents : List Event := (raw.take 5).map (fun op ↦ ⟨input.env, 0, op⟩)
def optionalEvent : Event := ⟨SystemInstrument.bind input.env "rv_guard_read_present" 0, 0,
  SystemGuardRead.operation [dynamic] ⟨.lit 5000, .ns⟩⟩
def skippedEvents : List Event := initialEvents ++ [optionalEvent]
def takenEvents : List Event := skippedEvents ++ [⟨input.env, 0, childOp⟩]

theorem input_shape : input.body =
    .seq (.op (raw.get ⟨0, by decide +kernel⟩))
      (.seq (.op (raw.get ⟨1, by decide +kernel⟩))
        (.seq (.op (raw.get ⟨2, by decide +kernel⟩))
          (.seq (.op (raw.get ⟨3, by decide +kernel⟩))
            (.seq (.op fixed) (.seq readLoop (.guard groups (.op childOp))))))) := rfl

theorem loop_paths (events : List Event) :
    paths noCalls input.env 0 readLoop events ↔ events = [optionalEvent] := by
  change (∃ a b, a = [optionalEvent] ∧ b = [] ∧ events = a ++ b) ↔ _
  simp

theorem source_paths (events : List Event) : paths noCalls input.env 0 input.body events ↔
    events = skippedEvents ∨ events = takenEvents := by
  rw [input_shape]
  simp only [paths, append]
  change (∃ a b, a = [_] ∧ (∃ c d, c = [_] ∧ (∃ e f, e = [_] ∧
    (∃ g h, g = [_] ∧ (∃ i j, i = [_] ∧
      (∃ k l, paths noCalls input.env 0 readLoop k ∧ (l = [] ∨ l = [_]) ∧ j = k ++ l) ∧
      h = i ++ j) ∧ f = g ++ h) ∧ d = e ++ f) ∧ b = c ++ d) ∧ events = a ++ b) ↔ _
  simp only [loop_paths]
  constructor
  · rintro ⟨a, b, rfl, ⟨c, d, rfl, ⟨e, f, rfl, ⟨g, h, rfl, ⟨i, j, rfl,
      ⟨k, l, rfl, chosen, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rcases chosen with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl,
        ⟨_, [], rfl, Or.inl rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl,
        ⟨_, _, rfl, Or.inr rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem skipped_reifies : Reifies skippedEvents SlowSkipped.ops := by
  change Reifies (initialEvents ++ [optionalEvent])
    (((raw.take 5).map (Materialize.instantiateOp [("n", 2)] 0)) ++
      [Materialize.instantiateOp [("rv_guard_read_present", 0), ("n", 2)] 0
        (SystemGuardRead.operation [dynamic] ⟨.lit 5000, .ns⟩)])
  apply reifies_append
  · exact reifies_map [("n", 2)] 0 (raw.take 5) (by decide +kernel)
  · unfold optionalEvent
    have scopeEqual : SystemInstrument.bind input.env "rv_guard_read_present" 0 =
        Materialize.envOf [("rv_guard_read_present", 0), ("n", 2)] :=
      (SystemWrapperScope.environment "rv_guard_read_present" 0 [("n", 2)]).symm
    rw [scopeEqual]
    exact .cons (by decide +kernel) .nil

theorem taken_reifies : Reifies takenEvents SlowTaken.ops := by
  change Reifies (skippedEvents ++ [⟨input.env, 0, childOp⟩]) (SlowSkipped.ops ++ [childOp])
  apply reifies_append skipped_reifies
  exact .cons (bindings := [("n", 2)]) (by decide +kernel) .nil

theorem path_bound (events : List Event)
    (permitted : paths noCalls input.env 0 input.body events) :
    ∃ ops, Reifies events ops ∧ ∃ certificate : VerifiedResources.Certificate
      SlowTaken.timing input.env SlowTaken.supply [] 3 (Materialize.asProgram ops),
      certificate.ledger.peak ≤ 3 ∧
        TextResourceAudit.completionNs SlowTaken.timing input.env ops ≤ 8500 := by
  rcases (source_paths events).mp permitted with rfl | rfl
  · exact ⟨SlowSkipped.ops, skipped_reifies, SlowSkipped.certificate.execution.region,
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

theorem selector_completion_fence :
    fixed.startAt.toNs input.env + opHoldNsAt SlowTaken.timing input.env fixed.kind = 6500 ∧
    optionalEvent.instruction.startAt.toNs optionalEvent.environment +
      opHoldNsAt SlowTaken.timing optionalEvent.environment optionalEvent.instruction.kind = 6500 ∧
    SystemScheduleFloor.check 6500 input.env 0 (.op childOp) = true := by decide +kernel

theorem complete_program (state : State (Matrix (Fin 8) (Fin 8) ℂ)) :
    AuthoredResourceSpec.machineBinds machineFields input SlowTaken.timing SlowTaken.supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨3, 8500⟩ ∧
    ∃ outputs : List (State (Matrix (Fin 8) (Fin 8) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf arena)) [] [] 0 input.env 0 input.body
        (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
        ∃ certificate : VerifiedResources.Certificate SlowTaken.timing input.env
          SlowTaken.supply [] 3 (Materialize.asProgram ops), certificate.ledger.peak ≤ 3 ∧
          TextResourceAudit.completionNs SlowTaken.timing input.env ops ≤ 8500 := by
  obtain ⟨physical, success⟩ := physical_success state
  obtain ⟨outputs, traced, _⟩ := execution_success (SystemPhysicalInstrument.leaf arena)
    [] [] 0 input.env 0 input.body (attach [] state) physical success
  refine ⟨by decide +kernel, by decide +kernel, outputs, traced, ?_⟩
  intro next member
  exact path_bound _ (actual_path (SystemPhysicalInstrument.leaf arena)
    (fun name _ _ _ ↦ .error (.callFuel name)) noCalls
    (fun _ _ _ _ _ impossible ↦ by cases impossible)
    input.env 0 input.body state outputs traced next member)

#verify_clean input_shape
#verify_clean loop_paths
#verify_clean source_paths
#verify_clean skipped_reifies
#verify_clean taken_reifies
#verify_clean path_bound
#verify_clean physical_success
#verify_clean selector_completion_fence
#verify_clean complete_program

end FormalRV.Examples.GuardEmpty.BranchCertificate
