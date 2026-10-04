import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Instrument.PotentialInventoryAssembly
import FormalRV.QParamSpecSys.Commands.DeclaredOperationLowerBounds
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA
import FormalRV.Compile.System.Protocol.SystemWrapperScope
import FormalRV.Compile.System.Physical.SystemPhysicalSuccess

/-! Independent finite audits of four actual guarded compiler outputs. Every syntactic guard
path has its own strict resource execution; the all-taken inventory supplies SSA only.
These small checks test the general proof infrastructure, not its large-program strategy.
-/
namespace FormalRV.Examples.GuardedScheduling.Resources
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open Materialize SystemInstrumentPaths SystemInstrumentTrace
open FormalRV.QParamSys.Parser
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace fast
sys_def program from "FormalRV/Examples/GuardedScheduling/fast.sysprog"
sys_contract_fields machine "machine" from "FormalRV/Examples/GuardedScheduling/fast.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/GuardedScheduling/fast.sysprog"
end fast
namespace gates
sys_def program from "FormalRV/Examples/GuardedScheduling/gates_one.sysprog"
sys_contract_fields machine "machine" from "FormalRV/Examples/GuardedScheduling/gates_one.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/GuardedScheduling/gates_one.sysprog"
end gates
namespace decoders
sys_def program from "FormalRV/Examples/GuardedScheduling/decoder_one.sysprog"
sys_contract_fields machine "machine" from "FormalRV/Examples/GuardedScheduling/decoder_one.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/GuardedScheduling/decoder_one.sysprog"
end decoders
namespace classical
sys_def program from "FormalRV/Examples/GuardedScheduling/classical_four.sysprog"
sys_contract_fields machine "machine" from
  "FormalRV/Examples/GuardedScheduling/classical_four.sysprog"
sys_contract_fields fields "spec" from "FormalRV/Examples/GuardedScheduling/classical_four.sysprog"
end classical

inductive Variant where
  | fast | gates | decoders | classical
  deriving DecidableEq

def file : Variant → SysFile
  | .fast => fast.program | .gates => gates.program
  | .decoders => decoders.program | .classical => classical.program
def machine : Variant → List (String × Nat)
  | .fast => fast.machine | .gates => gates.machine
  | .decoders => decoders.machine | .classical => classical.machine
def fields : Variant → List (String × Nat)
  | .fast => fast.fields | .gates => gates.fields
  | .decoders => decoders.fields | .classical => classical.fields
def upper : Variant → Nat
  | .fast => 2500 | .gates => 3500 | .decoders => 3200 | .classical => 2800
def timing : SysParams := ⟨1000, 200, 300, 1000, 1000, 700, 5000, 500⟩
def env : String → Nat := envOf []
def supply (variant : Variant) : MachineContract.Supply :=
  ⟨6, 0, if variant = .gates then 1 else 2, if variant = .decoders then 1 else 2,
    if variant = .classical then 4 else 8, 4, 2⟩

theorem written_inputs (variant : Variant) :
    AuthoredResourceSpec.machineBinds (machine variant) (file variant) timing (supply variant) =
      true ∧ AuthoredResourceSpec.readBudget (fields variant) = some ⟨6, upper variant⟩ ∧
      DeclaredLowerBounds.readLower (fields variant) = some ⟨4, 700⟩ := by
  cases variant <;> decide +kernel

def raw (variant : Variant) := SystemWrapperScope.leaves (file variant).body
def choose {α : Type} (items : List α) (a b : Bool) :=
  items.take 5 ++ (if a then (items.drop 5).take 1 else []) ++
    (items.drop 6).take 1 ++ (if b then (items.drop 7).take 1 else [])
def ops (variant : Variant) (a b : Bool) := choose (raw variant) a b
def events (variant : Variant) (a b : Bool) : List Event :=
  (ops variant a b).map (fun op ↦ ⟨env, 0, op⟩)
def noCalls : CallLanguages := fun _ _ _ _ ↦ False

theorem source_choices (variant : Variant) (trace : List Event)
    (allowed : paths noCalls env 0 (file variant).body trace) :
    ∃ a b, trace = events variant a b := by
  cases variant
  all_goals
    rcases allowed with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨_, _, rfl, tail, rfl⟩
    rcases tail with ⟨_, _, (rfl | rfl), tail, rfl⟩
  all_goals rcases tail with ⟨_, _, rfl, (rfl | rfl), rfl⟩
  all_goals first
    | exact ⟨false, false, rfl⟩
    | exact ⟨false, true, rfl⟩
    | exact ⟨true, false, rfl⟩
    | exact ⟨true, true, rfl⟩

theorem reified (variant : Variant) (a b : Bool) :
    Reifies (events variant a b) (ops variant a b) := by
  have result := reifies_map [] 0 (ops variant a b)
    (by cases variant <;> cases a <;> cases b <;> decide +kernel)
  convert result using 1
  cases variant <;> cases a <;> cases b <;> rfl

def order (variant : Variant) (a b : Bool) : List Nat :=
  ((List.finRange (ops variant a b).length).insertionSort (fun i j ↦
    Time.toNs env ((ops variant a b).get i).startAt ≤
      Time.toNs env ((ops variant a b).get j).startAt)).map Fin.val

def schedule (variant : Variant) (a b : Bool) : IndexedSchedule.Witness env (ops variant a b) :=
  (IndexedSchedule.read env (ops variant a b) (order variant a b)).get
    (by cases variant <;> cases a <;> cases b <;> decide +kernel)

def selected (variant : Variant) (a b : Bool) :=
  IndexedSchedule.select (ops variant a b) (schedule variant a b).order

theorem preserves_streams (variant : Variant) (a b : Bool) :
    ScheduledResources.preservesNamedOrder env (ops variant a b) (schedule variant a b) = true := by
  cases variant <;> cases a <;> cases b <;> decide +kernel

def physical (variant : Variant) (a b : Bool) :=
  (VerifiedResources.certify timing env (supply variant) [] 4
    (asProgram (selected variant a b))).get
      (by cases variant <;> cases a <;> cases b <;> decide +kernel)

theorem physical_bounds (variant : Variant) (a b : Bool) :
    (physical variant a b).ops = selected variant a b ∧
      (physical variant a b).ledger.peak = 4 ∧
      AuthoredResourceSpec.Budget.check ⟨6, upper variant⟩ (physical variant a b) = true := by
  cases variant <;> cases a <;> cases b <;> decide +kernel

theorem ssa (variant : Variant) (a b : Bool) :
    WholeTraceSSA.check env (ops variant a b) = true := by
  apply WholeTraceSSA.complete
  cases variant <;> cases a <;> cases b <;> decide +kernel

def totals : Totals := ⟨.lit 4, .lit 2, .lit 2, .lit 0⟩

theorem declarations (variant : Variant) (a b : Bool) :
    (file variant).totals = some totals ∧
      VerifiedResources.parametersDeclared env (file variant) totals = true ∧
      (ops variant a b).all (VerifiedResources.withinDeclarations env totals) = true := by
  cases variant <;> cases a <;> cases b <;> decide +kernel

theorem machine_capacity_controls :
    (VerifiedResources.certify timing env {(supply .fast) with gates := 1} [] 4
      (asProgram (selected .fast true true))).isNone = true ∧
    (VerifiedResources.certify timing env {(supply .fast) with decoders := 1} [] 4
      (asProgram (selected .fast true true))).isNone = true ∧
    (VerifiedResources.certify timing env {(supply .fast) with classicalBitsPerUs := 4} [] 4
      (asProgram (selected .fast true true))).isNone = true ∧
    (VerifiedResources.certify timing env {(supply .fast) with qubits := 3} [] 4
      (asProgram (selected .fast true true))).isNone = true := by
  decide +kernel

theorem decoder_latency_control :
    (VerifiedResources.certify {timing with decoderLatencyNs := 701} env (supply .fast) [] 4
      (asProgram (selected .fast true true))).isNone = true := by
  decide +kernel

theorem lower_domain_nonempty (variant : Variant) (a b : Bool) :
    ∃ checked : VerifiedResources.Certificate timing env (supply variant) [] 4
      (asProgram (selected variant a b)),
      ProgramResourceBounds.SameInstructions (ops variant a b) checked.ops := by
  refine ⟨physical variant a b, ?_⟩
  rw [(physical_bounds variant a b).1]
  exact (schedule variant a b).ops_perm.map ProgramResourceBounds.withoutStart

def lowerEvidence (variant : Variant) (a b : Bool) :
    DeclaredLowerBounds.OperationCertificate (fields variant) timing env (ops variant a b) 4 where
  lower := ⟨4, 700⟩
  declared := (written_inputs variant).2.2
  initialQubits := Nat.le_refl _
  latency := by cases variant <;> cases a <;> cases b <;> decide +kernel

theorem every_source_path (variant : Variant) (trace : List Event)
    (allowed : paths noCalls env 0 (file variant).body trace) :
    ∃ raw, Reifies trace raw ∧ WholeTraceSSA.check env raw = true ∧
      ∃ ordered : IndexedSchedule.Witness env raw,
        ScheduledResources.preservesNamedOrder env raw ordered = true ∧
        ∃ checked : VerifiedResources.Certificate timing env (supply variant) [] 4
          (asProgram (IndexedSchedule.select raw ordered.order)),
          checked.ops = IndexedSchedule.select raw ordered.order ∧
          AuthoredResourceSpec.Budget.check ⟨6, upper variant⟩ checked = true ∧
          ∀ (body : SysProg) (candidate : VerifiedResources.Certificate timing env
            (supply variant) [] 4 body), ProgramResourceBounds.SameInstructions raw candidate.ops →
            4 ≤ candidate.ledger.peak ∧
              700 ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  obtain ⟨a, b, rfl⟩ := source_choices variant trace allowed
  exact ⟨ops variant a b, reified variant a b, ssa variant a b, schedule variant a b,
    preserves_streams variant a b, physical variant a b,
    (physical_bounds variant a b).1, (physical_bounds variant a b).2.2,
    fun _ candidate same ↦ (lowerEvidence variant a b).every_schedule candidate same⟩

theorem physical_success (variant : Variant) : SystemInstrumentSequence.Succeeds
    (SystemInstrument.run (SystemPhysicalInstrument.leaf (⟨.data, 0⟩ : SystemEncoder.Block 2))
      (fun name _ _ _ ↦ .error (.callFuel name)) env 0 (file variant).body) := by
  apply SystemInstrumentSuccess.checked _ _
    (fun env _ op ↦
      (SystemPhysicalInstrument.read env (⟨.data, 0⟩ : SystemEncoder.Block 2) op).isSome)
    (fun _ _ _ ↦ false)
  · exact SystemPhysicalSuccess.leaf_succeeds _
  · intro _ _ _ impossible
    cases impossible
  · cases variant <;> decide +kernel

theorem actual_source_choices {α : Type*} (variant : Variant)
    (original : SystemInstrument.Leaf α) (state : FormalRV.QParamPPM.Instrument.State α)
    (outputs : List (FormalRV.QParamPPM.Instrument.State (α × List Event)))
    (success : SystemInstrument.run (SystemInstrumentTrace.leaf original)
      (fun name _ _ _ ↦ .error (.callFuel name)) env 0 (file variant).body
      (attach [] state) = .ok outputs) :
    ∀ next ∈ outputs, ∃ a b, next.quantum.2 = events variant a b := by
  intro next member
  apply source_choices variant next.quantum.2
  exact actual_path original _ noCalls (by
    intro name args start state outputs impossible
    cases impossible) env 0 (file variant).body state outputs success next member

#verify_clean written_inputs
#verify_clean source_choices
#verify_clean reified
#verify_clean schedule
#verify_clean preserves_streams
#verify_clean physical
#verify_clean physical_bounds
#verify_clean ssa
#verify_clean declarations
#verify_clean machine_capacity_controls
#verify_clean decoder_latency_control
#verify_clean lower_domain_nonempty
#verify_clean lowerEvidence
#verify_clean every_source_path
#verify_clean physical_success
#verify_clean actual_source_choices
end FormalRV.Examples.GuardedScheduling.Resources
