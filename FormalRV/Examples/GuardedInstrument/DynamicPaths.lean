import FormalRV.Examples.GuardedInstrument.BranchResources
import FormalRV.QParamSpecSys.Instrument.SystemPathChoices
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentExpansion
import FormalRV.Compile.System.Physical.SystemPhysicalSuccess

/-! Two distinct loop occurrences have independently chosen paths. Each path is checked at
the changed machine point (150 ns gates, 500 ns measurements, 1500 ns decoding, 250 ns selection).
The proof connects these finite resource certificates to the original loop syntax. -/
namespace FormalRV.Examples.GuardedInstrument.DynamicPaths
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open SystemInstrument SystemInstrumentTrace SystemInstrumentPaths
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FF
sys_certify_scheduled_resources from "FormalRV/Examples/GuardedInstrument/guard_loop_ff.sysprog"
end FF
namespace FT
sys_certify_scheduled_resources from "FormalRV/Examples/GuardedInstrument/guard_loop_ft.sysprog"
end FT
namespace TF
sys_certify_scheduled_resources from "FormalRV/Examples/GuardedInstrument/guard_loop_tf.sysprog"
end TF
namespace TT
sys_certify_scheduled_resources from "FormalRV/Examples/GuardedInstrument/guard_loop_tt.sysprog"
end TT

sys_def source from "FormalRV/Examples/GuardedInstrument/guard_loop.sysprog"
sys_contract_fields machineFields "machine" from
  "FormalRV/Examples/GuardedInstrument/guard_loop.sysprog"
sys_contract_fields specFields "spec" from "FormalRV/Examples/GuardedInstrument/guard_loop.sysprog"

def frame : SysOp := SystemGuardRead.operation [⟨.var "i", .var "i", .c⟩] ⟨.lit 2500, .ns⟩
def pulse : SysOp :=
  { kind := .gate1q 0, qubits := [Site.dataAt (.var "i")], startAt := ⟨.lit 2750, .ns⟩ }
def body : SysProg := .seq (.op frame) (.guard frame.reads (.op pulse))
def scope (i : Nat) := Materialize.envOf [("i", i)]
def chosen (bit : Bool) : List SysOp := [frame] ++ if bit then [pulse] else []
def turn (i : Nat) (bit : Bool) :=
  (chosen bit).map (fun op ↦ (⟨scope i, i * 1000, op⟩ : Event))
def prior := FF.ops.take 3
def trace (a b : Bool) :=
  prior.map (fun op ↦ (⟨source.env, 0, op⟩ : Event)) ++ turn 0 a ++ turn 1 b

theorem source_shape : source.body =
    .seq (.op (FF.ops.get ⟨0, by decide +kernel⟩))
      (.seq (.op (FF.ops.get ⟨1, by decide +kernel⟩))
        (.seq (.op (FF.ops.get ⟨2, by decide +kernel⟩))
          (.forRange "i" (.lit 0) (.lit 2) ⟨.lit 1000, .ns⟩ body))) := rfl

theorem source_paths (events : List Event)
    (permitted : paths BranchResources.noCalls source.env 0 source.body events) :
    ∃ a b : Bool, events = trace a b := by
  rw [source_shape] at permitted
  rcases permitted with ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, loop, rfl⟩, rfl⟩, rfl⟩
  rcases loop with ⟨_, _, first, ⟨_, _, second, rfl, rfl⟩, rfl⟩
  rcases first with ⟨_, _, rfl, (rfl | rfl), rfl⟩ <;>
    rcases second with ⟨_, _, rfl, (rfl | rfl), rfl⟩
  all_goals simp only [trace, turn, chosen, scope, SystemInstrumentExpansion.env_cons]
  · exact ⟨false, false, rfl⟩
  · exact ⟨false, true, rfl⟩
  · exact ⟨true, false, rfl⟩
  · exact ⟨true, true, rfl⟩

def selectedOps (a b : Bool) : List SysOp :=
  prior ++ (chosen a).map (Materialize.instantiateOp [("i", 0)] 0) ++
    (chosen b).map (Materialize.instantiateOp [("i", 1)] 1000)

theorem reifies_choices (a b : Bool) : Reifies (trace a b) (selectedOps a b) := by
  apply reifies_append
  · apply reifies_append
    · exact reifies_map [] 0 prior (by decide +kernel)
    · exact reifies_map [("i", 0)] 0 (chosen a) (by cases a <;> decide +kernel)
  · exact reifies_map [("i", 1)] 1000 (chosen b) (by cases b <;> decide +kernel)

theorem all_paths_certified : ResourceFamily FF.timing source.env FF.supply [] 2
    (paths BranchResources.noCalls source.env 0 source.body) := by
  intro events permitted
  obtain ⟨a, b, rfl⟩ := source_paths events permitted
  refine ⟨selectedOps a b, reifies_choices a b, ?_⟩
  cases a <;> cases b
  · exact ⟨FF.certificate.execution.region⟩
  · exact ⟨FT.certificate.execution.region⟩
  · exact ⟨TF.certificate.execution.region⟩
  · exact ⟨TT.certificate.execution.region⟩

theorem hand_bounds :
    TextResourceAudit.ScheduledMatches FF.certificate 2 3750 ∧
    TextResourceAudit.ScheduledMatches FT.certificate 2 3900 ∧
    TextResourceAudit.ScheduledMatches TF.certificate 2 3750 ∧
    TextResourceAudit.ScheduledMatches TT.certificate 2 3900 := by decide +kernel

theorem source_declarations :
    AuthoredResourceSpec.machineBinds machineFields source FF.timing FF.supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨2, 3900⟩ ∧
    source.totals = FF.program.totals := by decide +kernel

theorem quantum_paths {α : Type*} (original : Leaf α)
    (state : FormalRV.QParamPPM.Instrument.State α)
    (outputs : List (FormalRV.QParamPPM.Instrument.State (α × List Event)))
    (success : execute (leaf original) [] [] 0 source.env 0 source.body
      (attach [] state) = .ok outputs) :
    ∀ next ∈ outputs, ∃ a b : Bool, next.quantum.2 = trace a b := by
  intro next member
  apply source_paths
  exact actual_path original (fun name _ _ _ ↦ .error (.callFuel name))
    BranchResources.noCalls (fun _ _ _ _ _ impossible ↦ by cases impossible)
    source.env 0 source.body state outputs success next member

def supported : Environment → Nat → SysOp → Bool :=
  fun env _ op ↦ (SystemPhysicalInstrument.read env GuardRead.arena op).isSome

theorem source_supported :
    SystemInstrumentAudit.check supported (fun _ _ _ ↦ false) source.env 0 source.body = true := by
  decide +kernel

theorem physical_succeeds : SystemInstrumentSequence.Succeeds
    (execute (SystemPhysicalInstrument.leaf GuardRead.arena) [] [] 0 source.env 0 source.body) :=
  SystemInstrumentSuccess.execute_checked _ [] [] 0 supported (fun _ _ _ ↦ false)
    (SystemPhysicalSuccess.leaf_succeeds GuardRead.arena)
    (fun _ _ _ impossible ↦ by cases impossible) source.env 0 source.body source_supported

theorem choice_bound (a b : Bool) :
    ∃ certificate : VerifiedResources.Certificate FF.timing source.env FF.supply [] 2
      (Materialize.asProgram (selectedOps a b)),
      certificate.ledger.peak ≤ 2 ∧
        TextResourceAudit.completionNs FF.timing source.env (selectedOps a b) ≤ 3900 := by
  cases a <;> cases b
  · exact ⟨FF.certificate.execution.region, by decide +kernel, by decide +kernel⟩
  · exact ⟨FT.certificate.execution.region, by decide +kernel, by decide +kernel⟩
  · exact ⟨TF.certificate.execution.region, by decide +kernel, by decide +kernel⟩
  · exact ⟨TT.certificate.execution.region, by decide +kernel, by decide +kernel⟩

theorem complete_loop_resource_spec
    (state : FormalRV.QParamPPM.Instrument.State (Matrix (Fin 4) (Fin 4) ℂ)) :
    AuthoredResourceSpec.machineBinds machineFields source FF.timing FF.supply = true ∧
    AuthoredResourceSpec.readBudget specFields = some ⟨2, 3900⟩ ∧
    source.totals = FF.program.totals ∧
    ∃ outputs : List (FormalRV.QParamPPM.Instrument.State
      (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf GuardRead.arena)) [] [] 0 source.env 0
        source.body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ a b : Bool, Reifies next.quantum.2 (selectedOps a b) ∧
        ∃ certificate : VerifiedResources.Certificate FF.timing source.env FF.supply [] 2
          (Materialize.asProgram (selectedOps a b)),
          certificate.ledger.peak ≤ 2 ∧
            TextResourceAudit.completionNs FF.timing source.env (selectedOps a b) ≤ 3900 := by
  obtain ⟨physical, success⟩ := physical_succeeds state
  obtain ⟨outputs, traced, _⟩ := execution_success (SystemPhysicalInstrument.leaf GuardRead.arena)
    [] [] 0 source.env 0 source.body (attach [] state) physical success
  refine ⟨source_declarations.1, source_declarations.2.1, source_declarations.2.2,
    outputs, traced, ?_⟩
  intro next member
  obtain ⟨a, b, same⟩ := quantum_paths _ state outputs traced next member
  exact ⟨a, b, same ▸ reifies_choices a b, choice_bound a b⟩

#verify_clean source_shape
#verify_clean source_paths
#verify_clean reifies_choices
#verify_clean all_paths_certified
#verify_clean hand_bounds
#verify_clean source_declarations
#verify_clean quantum_paths
#verify_clean source_supported
#verify_clean physical_succeeds
#verify_clean choice_bound
#verify_clean complete_loop_resource_spec
end FormalRV.Examples.GuardedInstrument.DynamicPaths
