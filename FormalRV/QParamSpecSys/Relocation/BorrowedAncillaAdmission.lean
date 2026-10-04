import FormalRV.QParamSpecSys.Relocation.BorrowedAncillaOperations
import FormalRV.QParamSpecSys.Relocation.RegisterOffsetAdmission

/-! Static opcode admission is separate from injective lifetime transport. These
rules check the syntactic register restrictions as well as evaluated arities;
an operand image alone would not exclude a hidden legacy consumption field. -/
namespace FormalRV.QParamSpecSys.BorrowedAncillaAdmission
open FormalRV.System.SysProg BorrowedAncillaOperations
set_option autoImplicit false

theorem register_supported (env : String → Nat) (op : SysOp)
    (accepted : VerifiedResources.supported env op = true) :
    VerifiedResources.supported env (QuantumRegisterMap.operation register op) = true := by
  have physical (r : Reg) :
      ((register r == .data) || (register r == .anc)) = ((r == .data) || (r == .anc)) := by
    cases r <;> rfl
  have anc (sites : List Site) (good : sites.all (fun s ↦ s.reg == .anc) = true) :
      sites.all (fun s ↦ register s.reg == .anc) = true := by
    apply List.all_eq_true.mpr
    intro s member
    have same := List.all_eq_true.mp good s member
    have same : s.reg = .anc := beq_iff_eq.mp same
    rw [same]
    rfl
  have keys : Lifetimes.keysOf env 1 (op.qubits.map (QuantumRegisterMap.site register)) =
      (Lifetimes.keysOf env 1 op.qubits).map (fun k ↦ (register k.1, k.2)) := by
    simp only [Lifetimes.keysOf, List.flatMap_map, List.map_flatMap]
    apply congrArg (List.flatMap · op.qubits)
    funext s
    cases endpoint : s.hi <;>
      simp [Lifetimes.siteKeys, siteKeysAt, QuantumRegisterMap.site, endpoint, List.map_map]
  simp only [VerifiedResources.supported, QuantumRegisterMap.operation, keys,
    List.length_map, List.all_append, List.all_map, Function.comp_def,
    QuantumRegisterMap.site, physical, List.isEmpty_map] at accepted ⊢
  cases tag : op.kind <;> simp only [tag] at accepted ⊢
  all_goals first
    | exact accepted
    | simp only [Bool.and_eq_true] at accepted ⊢
  all_goals aesop

theorem supported (env : String → Nat) (data ancilla syndrome : Nat) (op : SysOp)
    (accepted : VerifiedResources.supported env op = true) :
    VerifiedResources.supported env (operation env data ancilla syndrome op) = true := by
  apply register_supported
  rw [RegisterOffsetAdmission.supported]
  exact accepted

theorem timed (timing : SysParams) (env : String → Nat) (data ancilla syndrome : Nat)
    (op : SysOp) :
    MachineContract.timed timing env (operation env data ancilla syndrome op) =
      MachineContract.timed timing env op := by
  cases kind : op.kind <;>
    simp only [MachineContract.timed, operation, QuantumRegisterImages.operation,
      QuantumRegisterMap.operation, RegisterOffset.operation, kind, List.isEmpty_map]

#verify_clean register_supported
#verify_clean supported
#verify_clean timed
end FormalRV.QParamSpecSys.BorrowedAncillaAdmission
