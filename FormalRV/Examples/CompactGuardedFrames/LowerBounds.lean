import FormalRV.Examples.CompactGuardedFrames.SourceSSA
import FormalRV.QParamSpecSys.Instrument.SystemMandatoryWork
import FormalRV.QParamSpecSys.Guarded.GuardedNamedBoundary
import FormalRV.QParamSpecSys.LowerBounds.ServiceWork

/-! One proved mandatory decoder per gadget yields a source-linked lower bound for every
count, every guard outcome, and every independently admitted schedule. Decoder latency and
decoder capacity remain quantified machine parameters; emitted timestamps are not premises.
-/
namespace FormalRV.Examples.CompactGuardedFrames.LowerBounds
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace SystemMandatoryWork
open SourceSSA
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def metric (op : SysOp) : Nat := if ServiceWork.isDecoder op then 1 else 0
def weight (event : Event) := metric event.instruction
def noCalls : CallLanguages := fun _ _ _ _ ↦ False

theorem metric_image (bindings : Bindings) (offset : Nat) (op : SysOp)
    (_closed : opClosed bindings op = true) :
    weight ⟨envOf bindings, offset, op⟩ = metric (instantiateOp bindings offset op) := by
  cases kind : op.kind <;>
    simp [weight, metric, ServiceWork.isDecoder, instantiateOp, substOp, kind]

theorem metric_count (ops : List SysOp) :
    (ops.map metric).sum = ops.countP ServiceWork.isDecoder := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp [metric, List.countP_cons, ih, Nat.add_comm]

theorem cell_floor (scope : SystemInstrument.Environment) (start : Nat) :
    floor weight (fun _ _ _ ↦ 0) scope start cell.body = 1 := by rfl

theorem cell_bound (scope : SystemInstrument.Environment) (start : Nat) (trace : List Event)
    (permitted : paths noCalls scope start cell.body trace) : 1 ≤ amount weight trace := by
  rw [← cell_floor scope start]
  exact source_floor weight noCalls (fun _ _ _ ↦ 0)
    (fun _ _ _ _ impossible ↦ False.elim impossible) scope start cell.body trace permitted

theorem calls_bound (variant : Variant) (n : Nat) (name : String) (args : List Nat) (start : Nat)
    (trace : List Event)
    (permitted : GuardedNamedBoundary.callLanguages (output variant).gadgets (globals n) 0
      name args start trace) : 1 ≤ amount weight trace := by
  rw [gadgets_same] at permitted
  unfold GuardedNamedBoundary.callLanguages at permitted
  cases named : (cell.name == name) with
  | false => simp [List.find?, named] at permitted
  | true =>
    simp only [List.find?, named, if_true] at permitted
    split at permitted
    · exact cell_bound _ _ trace permitted
    · exact False.elim permitted

theorem program_floor (variant : Variant) (n : Nat) :
    floor weight (fun _ _ _ ↦ 1) (scope n) 0 (output variant).body = 2 * n := by
  rw [source_shape]
  simp [floor, scope, globals, envOf, nexpr_eval,
    List.sum_replicate, Nat.mul_comm]

theorem decoder_count (variant : Variant) (n : Nat) (trace : List Event)
    (permitted : SystemExecutionPaths.language (output variant).gadgets (globals n) 1
      (scope n) 0 (output variant).body trace)
    (ops : List SysOp) (exact : Reifies trace ops) : 2 * n ≤ ops.countP ServiceWork.isDecoder := by
  have result := reified_floor weight metric metric_image
    (GuardedNamedBoundary.callLanguages (output variant).gadgets (globals n) 0)
    (fun _ _ _ ↦ 1) (calls_bound variant n) (scope n) 0 (output variant).body
    trace permitted ops exact
  simpa only [program_floor, metric_count] using result

theorem decoder_count_invariant {original candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions original candidate) :
    candidate.countP ServiceWork.isDecoder = original.countP ServiceWork.isDecoder := by
  have result := (same.map metric).sum_eq
  simpa only [List.map_map, Function.comp_def, ProgramResourceBounds.withoutStart,
    metric, ServiceWork.isDecoder, ← metric_count] using result

theorem every_schedule (variant : Variant) (n : Nat) (trace : List Event)
    (permitted : SystemExecutionPaths.language (output variant).gadgets (globals n) 1
      (scope n) 0 (output variant).body trace)
    (ops : List SysOp) (exact : Reifies trace ops)
    {timing : SysParams} {supply : MachineContract.Supply} {program : SysProg}
    (candidate : VerifiedResources.Certificate timing (scope 0) supply [] 2 program)
    (same : ProgramResourceBounds.SameInstructions ops candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      2 * n * timing.decoderLatencyNs ≤ supply.decoders *
        TextResourceAudit.completionNs timing (scope 0) candidate.ops := by
  have work := ProgramResourceBounds.work_le_capacity_time candidate .decoders
    (TextResourceAudit.completionNs timing (scope 0) candidate.ops)
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  have paid := (ServiceWork.decoders_lower timing (scope 0) [] candidate.ops
    candidate.supportedTrace).trans work
  have count := decoder_count variant n trace permitted ops exact
  rw [← decoder_count_invariant same] at count
  refine ⟨ProgramResourceBounds.data_qubit_floor candidate, ?_⟩
  exact (Nat.mul_le_mul_right timing.decoderLatencyNs count).trans
    ((Nat.le_add_right _ _).trans paid)

#verify_clean metric_image
#verify_clean metric_count
#verify_clean cell_floor
#verify_clean cell_bound
#verify_clean calls_bound
#verify_clean program_floor
#verify_clean decoder_count
#verify_clean decoder_count_invariant
#verify_clean every_schedule
end FormalRV.Examples.CompactGuardedFrames.LowerBounds
