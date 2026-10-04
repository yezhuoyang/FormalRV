import FormalRV.Examples.GE2021Readout.SurgerySource
import FormalRV.QParamSpecSys.Normalization.NormalizedExecution
import FormalRV.QParamSpecSys.Decode.ProtocolAssembly
import FormalRV.QParamSpecSys.CallExecution.ReadyPermutedExecution

/-! One local surgery round. All 55 surgery ancillas stay allocated, including those
untouched by this round. The two measurement records remain pending decoder obligations. -/
namespace FormalRV.Examples.GE2021Readout.SurgeryLeaf
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys
open SurgerySource Lifetimes ClosedExecutionEpoch
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 1200000
set_option Elab.async false

def anc (n : Nat) : Site := ⟨.anc, .lit n, none, none⟩
def data (n : Nat) : Site := ⟨.data, .lit n, none, some 2⟩
def dataRange (lo hi : Nat) : Site := ⟨.data, .lit lo, some (.lit hi), none⟩
def op (kind : SysOpKind) (time : Nat) (sites : List Site) : SysOp :=
  {kind := kind, qubits := sites, startAt := ⟨.lit time, .ns⟩}
def measure (time qubit record : Nat) : SysOp :=
  {op (.measure 0) time [anc qubit] with writes := [⟨.lit record, .lit record, .c⟩]}

def operations (round : Nat) : List SysOp :=
  [op (.gate1q 0) 0 [anc (round * 2 + 1)],
   op .route 40 [anc (round * 2 + 1), dataRange 0 16]] ++
  (List.range 17).map (fun j ↦
    op (.gate2q 1) (1540 + j * 80) [anc (round * 2 + 1), data j]) ++
  [op .route 2900 [anc (round * 2 + 1), dataRange 17 26]] ++
  (List.range 10).map (fun j ↦
    op (.gate2q 1) (4400 + j * 80) [anc (round * 2 + 1), data (17 + j)]) ++
  [op .route 5200 [anc (round * 2 + 1), anc 0],
   op (.gate2q 0) 6700 [anc (round * 2 + 1), anc 0],
   measure 6780 (round * 2 + 1) (round * 2),
   op (.gate1q 0) 7480 [anc (round * 2 + 2)],
   op .route 7520 [anc (round * 2 + 2), anc 0],
   op (.gate2q 0) 9020 [anc (round * 2 + 2), anc 0],
   measure 9100 (round * 2 + 2) (round * 2 + 1)]

theorem source_template (round : Nat) :
    NormalizedExecution.operations env (localOps round) = operations round := by
  simp [NormalizedExecution.operations, OperandNormalization.operation,
    RegisterOffset.operation, RegisterOffset.site, RegisterOffset.band,
    PayloadNormalization.operation, PayloadNormalization.kind,
    localOps, SurgerySource.operations, bindings, scope, templates,
    Materialize.instantiateOp, Materialize.literalBindings,
    substOp, substIdx, nexpr_eval, Time.toNs,
    operations, op, anc, data, dataRange, measure, List.range_succ]

def inputs : List Key := VerifiedResources.dataInputs 27 ++
  (List.range 55).map (fun i ↦ (.anc, i))

sys_ledger finalMemory := run Input.timing env (operations 0) (initial inputs)

theorem memory_run : run Input.timing env (operations 0) (initial inputs) =
    some finalMemory := by decide +kernel

def finalProtocol : ProtocolAssembly.Execution Input.timing env (operations 0)
    (Protocol.initial []) := by protocol_run_by_parts

def saved : ExecutionComposition.Certificate Input.timing env (operations 0)
    (initial inputs) (Protocol.initial []) 82 where
  memoryAfter := finalMemory
  protocolAfter := finalProtocol.final
  lifetime := memory_run
  protocol := finalProtocol.run
  peakBound := by decide +kernel

theorem ready : ReadyBoundary inputs 9800 82 saved.memoryAfter saved.protocolAfter := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    saved.peakBound, by decide +kernel⟩
  have checked : finalMemory.live.all (fun lease ↦ decide (lease.busyUntil ≤ 9800)) =
      true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem records : saved.protocolAfter.records =
    [⟨(.c, 0), 7480, none⟩, ⟨(.c, 1), 9800, none⟩] := by rfl

set_option maxRecDepth 10000 in
theorem capacity : MachineContract.check Input.timing env Input.supply 82 (operations 0) =
    true := by decide +kernel

#verify_clean source_template
#verify_clean memory_run
#verify_clean finalProtocol
#verify_clean saved
#verify_clean ready
#verify_clean records
#verify_clean capacity
end FormalRV.Examples.GE2021Readout.SurgeryLeaf
