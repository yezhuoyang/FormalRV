import FormalRV.QParamSpecSys.Guarded.GuardedCallContracts
import FormalRV.QParamSpecSys.CallMemory.BorrowedInference
import FormalRV.QParamSpecSys.Instrument.SystemExecutionPaths

/-! Infer one fixed guarded interface from a source's potential inventory. The canonical
borrowed-input scanner supplies identities; declared qubit room supplies private slots.
Boundary checks apply to the potential inventory, but no lifetime/protocol state is obtained
from that inventory. Those proofs must still hold for each actual guarded path.
-/
namespace FormalRV.QParamSpecSys.GuardedInterfaceInference
open List
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface
set_option autoImplicit false

def borrowed (env : String → Nat) (raw : List SysOp) : List Lifetimes.Key :=
  (BorrowedInference.infer env raw).2.eraseDups

def privateKeys (env : String → Nat) (raw : List SysOp) : List Lifetimes.Key :=
  (BorrowedInference.infer env raw).1.eraseDups

structure Certificate (env : String → Nat) (raw : List SysOp)
    (reservation : GadgetServices.Reservation) (qubits : Nat) where
  interface : Interface
  window : interface.reservation = reservation
  inputs : interface.borrowed = borrowed env raw
  privateOrigins : interface.privateKeys = privateKeys env raw
  budget : interface.borrowed.length + interface.privateSlots = qubits
  valid : (interface.summary []).valid = true
  boundary : raw.all (GuardedCallContracts.respects env interface) = true

def infer (env : String → Nat) (raw : List SysOp)
    (reservation : GadgetServices.Reservation) (qubits : Nat) :
    Option (Certificate env raw reservation qubits) := do
  if ordered : reservation.startNs ≤ reservation.finishNs then
    if room : (borrowed env raw).length ≤ qubits then
      let interface : Interface :=
        ⟨reservation, ordered, borrowed env raw, privateKeys env raw,
          qubits - (borrowed env raw).length⟩
      if valid : (interface.summary []).valid = true then
        if boundary : raw.all (GuardedCallContracts.respects env interface) = true then
          return ⟨interface, rfl, rfl, rfl, Nat.add_sub_of_le room, valid, boundary⟩
        else none
      else none
    else none
  else none

/-- A single static boundary proof covers every subtrace, including a path that does not
touch a borrowed input at all. It does not assert that every subtrace can execute. -/
theorem Certificate.within {env : String → Nat} {raw : List SysOp}
    {reservation : GadgetServices.Reservation} {qubits : Nat}
    (certificate : Certificate env raw reservation qubits)
    {full : List Event} (reified : Reifies full raw)
    (allowed : Language) (included : ∀ events, allowed events → events <+ full) :
    GuardedCallContracts.Within env certificate.interface allowed := by
  intro events permitted
  obtain ⟨ops, image, selected⟩ := SystemPotentialSSA.reifies_sublist reified
    (included events permitted)
  exact ⟨ops, image, List.all_eq_true.mpr (fun op member ↦
    List.all_eq_true.mp certificate.boundary op (selected.subset member))⟩

/-- The inferred source language supplies inclusion without enumerating branch assignments. -/
theorem Certificate.source_within {env : String → Nat} {raw : List SysOp}
    {reservation : GadgetServices.Reservation} {qubits : Nat}
    (certificate : Certificate env raw reservation qubits)
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (scope : String → Nat) (offset : Nat) (program : SysProg)
    (reified : Reifies
      (SystemPotentialSSA.executionInventory gadgets globals fuel scope offset program) raw) :
    GuardedCallContracts.Within env certificate.interface
      (SystemExecutionPaths.language gadgets globals fuel scope offset program) :=
  certificate.within reified _
    (SystemExecutionPaths.sublist_inventory gadgets globals fuel scope offset program)

#verify_clean infer
#verify_clean Certificate.within
#verify_clean Certificate.source_within
end FormalRV.QParamSpecSys.GuardedInterfaceInference
