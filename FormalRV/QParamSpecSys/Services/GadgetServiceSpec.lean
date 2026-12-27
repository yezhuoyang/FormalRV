import FormalRV.QParamSpecSys.Services.GadgetServices
import FormalRV.QParamSpecSys.Certificate.AuthoredResourceSpec

/-!
# Gadget service certificates bound to named specification fields

This module binds modular service certificates to the complete, unit-checked named specification fields:
`readProfile` reads a gadget's profile, `AuthoredGroup` packages a certified group, `certify` produces
one, and `AuthoredGroup.load_bound` is its load bound.
-/
namespace FormalRV.QParamSpecSys.GadgetServiceSpec
open FormalRV.System.SysProg GadgetServices

def readProfile (fields : List (String × Nat)) (name : String) : Option Profile := do
  let field := fun key ↦ AuthoredResourceSpec.required fields (name ++ "_reserved_" ++ key)
  return ⟨← field "gates", ← field "factories", ← field "decoders",
    ← field "classical_data_bandwidth", ← field "qubit_routing_bandwidth",
    ← field "ancilla_bandwidth"⟩

structure AuthoredGroup (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (fields : List (String × Nat))
    (name : String) (start finish : Nat) (ops : List SysOp) where
  group : CertifiedGroup timing env extra
  named : readProfile fields name = some group.reservation.profile
  startBound : group.reservation.startNs = start
  finishBound : group.reservation.finishNs = finish
  exactOps : group.ops = ops

/-- Missing profile fields and under-declared resources fail; no machine-sized defaults. -/
def certify (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (fields : List (String × Nat))
    (name : String) (start finish : Nat) (ops : List SysOp) :
    Option (AuthoredGroup timing env extra fields name start finish ops) := do
  match named : readProfile fields name with
  | none => none
  | some profile =>
    if accepted : GadgetServices.check timing env extra ⟨start, finish, profile⟩ ops then
      some ⟨⟨⟨start, finish, profile⟩, ops, accepted⟩, named, rfl, rfl, rfl⟩
    else none

theorem AuthoredGroup.load_bound {timing : SysParams} {env : String → Nat}
    {extra : MachineContract.Axis → SysOp → Nat} {fields : List (String × Nat)}
    {name : String} {start finish : Nat} {ops : List SysOp}
    (contract : AuthoredGroup timing env extra fields name start finish ops)
    (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing env axis (extra := extra))
      (MachineContract.traceWindows timing env ops) time ≤
        contract.group.reservation.load axis time := by
  simpa only [contract.exactOps] using!
    GadgetServices.check_load_bound contract.group.accepted axis time

#verify_clean AuthoredGroup.load_bound
end FormalRV.QParamSpecSys.GadgetServiceSpec
