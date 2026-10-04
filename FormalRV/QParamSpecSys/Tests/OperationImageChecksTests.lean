import FormalRV.QParamSpecSys.Certificate.OperationImageChecks
import FormalRV.QParamSpecSys.Relocation.BorrowedAncillaPlacement

/-! Controls for the bounded checker: namespace relocation succeeds, while changed timing,
aliased quantum operands, changed opcode and a missing instruction are rejected. -/
namespace FormalRV.QParamSpecSys.OperationImageChecksTests
open FormalRV.System.SysProg
set_option autoImplicit false

def env : String → Nat := fun _ ↦ 0
def placement := BorrowedAncillaPlacement.placement 2 0 2 (by decide +kernel)
def source : SysOp where
  kind := .gate1q 0
  qubits := [⟨.data, .lit 0, none, none⟩]
  startAt := ⟨.lit 5, .ns⟩
def target : SysOp := {source with qubits := [⟨.anc, .lit 0, none, none⟩]}
def later : SysOp := {target with startAt := ⟨.lit 6, .ns⟩}
def wrongKey : SysOp := {target with qubits := [⟨.anc, .lit 1, none, none⟩]}
def wrongKind : SysOp := {target with kind := .gate1q 1}

theorem accepted : List.Forall₂ (ResourceTransport.OpImage placement env env)
    [source, source] [target, target] := by
  set_option sys.operationImages.chunkSize 1 in
    sys_check_operation_images

theorem timing_rejected : ¬ ResourceTransport.OpImage placement env env source later := by
  decide +kernel

theorem identity_rejected : ¬ ResourceTransport.OpImage placement env env source wrongKey := by
  decide +kernel

theorem opcode_rejected : ¬ ResourceTransport.OpImage placement env env source wrongKind := by
  decide +kernel

example : True := by
  fail_if_success
    have invalid : List.Forall₂ (ResourceTransport.OpImage placement env env)
        [source] [later] := by sys_check_operation_images
  fail_if_success
    have invalid : List.Forall₂ (ResourceTransport.OpImage placement env env)
        [source] [wrongKey] := by sys_check_operation_images
  fail_if_success
    have invalid : List.Forall₂ (ResourceTransport.OpImage placement env env)
        [source] [wrongKind] := by sys_check_operation_images
  fail_if_success
    have invalid : List.Forall₂ (ResourceTransport.OpImage placement env env)
        [source, source] [target] := by sys_check_operation_images
  trivial

#verify_clean accepted
#verify_clean timing_rejected
#verify_clean identity_rejected
#verify_clean opcode_rejected
end FormalRV.QParamSpecSys.OperationImageChecksTests
