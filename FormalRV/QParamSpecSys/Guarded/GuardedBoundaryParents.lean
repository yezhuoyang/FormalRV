import FormalRV.QParamSpecSys.Guarded.GuardedBoundaryResources

/-! Admit a gadget's immediate children against its own fixed interface. The existing memory
ledger and service sweep check complete child windows, including idle borrowed/private ports.
Exact return identities connect this boundary ledger to the separately proved physical body.
This local receipt is intended to be retained by recursive, source-linked call evidence.
-/
namespace FormalRV.QParamSpecSys.GuardedBoundaryParents
open FormalRV.System.SysProg Lifetimes GadgetServices GuardedCallInterface
open SystemInstrumentTrace GuardedBoundaryAssembly
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat}
  {extra : MachineContract.Axis → SysOp → Nat}
  {interface : Interface} {protocol : Protocol.State} {trace : List Event}

def footprint : Entry timing env extra → List Key
  | .primitive op => LifetimeFrame.touched env op
  | .call implementation => implementation.summary.footprint

def inside (children : Block timing env extra trace) (interface : Interface) : Bool :=
  children.entries.all (fun entry ↦ (footprint entry).all interface.footprint.contains)

/-- Only immediate children are charged, and their full interfaces must fit the parent's.
The exported return identities are those of the actual local physical execution. -/
structure Receipt (children : Block timing env extra trace)
    (implementation : Implementation timing env extra interface protocol trace) where
  memory : CallMemory.Certificate timing env children.actions interface.borrowed
  peak : memory.final.peak ≤ interface.borrowed.length + interface.privateSlots
  services : ReservationAdmission.parentFits children.groups interface.reservation = true
  contained : inside children interface = true
  returned : ((CallLifetimeContract.retained interface.borrowed memory.final.outside).map
    Lease.key).Perm (implementation.summary.outputs.map Lease.key)

def check (children : Block timing env extra trace)
    (implementation : Implementation timing env extra interface protocol trace) :
    Option (Receipt children implementation) := do
  let memory ← CallMemory.certify timing env children.actions interface.borrowed
  if peak : memory.final.peak ≤ interface.borrowed.length + interface.privateSlots then
    if swept : ServiceSweepAdmission.parent children.groups interface.reservation = true then
      if contained : inside children interface = true then
        if returned : ((CallLifetimeContract.retained interface.borrowed memory.final.outside).map
            Lease.key).Perm (implementation.summary.outputs.map Lease.key) then
          return ⟨memory, peak,
            by simpa only [ServiceSweepAdmission.parent_eq] using swept, contained, returned⟩
        else none
      else none
    else none
  else none

variable {children : Block timing env extra trace}
  {implementation : Implementation timing env extra interface protocol trace}

theorem Receipt.services_at (receipt : Receipt children implementation)
    (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load children.groups axis time ≤ interface.reservation.load axis time :=
  (ReservationAdmission.parentFits_sound receipt.services).2.2 axis time

theorem Receipt.prefix_separation (receipt : Receipt children implementation)
    {front rest : List CallMemory.Event}
    (partition : CallMemory.events env children.actions = front ++ rest) :
    ∃ middle,
      CallMemory.run timing env front (CallMemory.initial interface.borrowed) = some middle ∧
      CallMemorySeparation.Separated middle ∧
      CallMemory.demand middle ≤ interface.borrowed.length + interface.privateSlots := by
  obtain ⟨middle, ran, separated, bound⟩ :=
    CallMemorySeparation.prefix_separated receipt.memory partition
  exact ⟨middle, ran, separated, bound.trans receipt.peak⟩

theorem Receipt.footprint (receipt : Receipt children implementation)
    (entry : Entry timing env extra) (member : entry ∈ children.entries) :
    footprint entry ⊆ interface.footprint := by
  intro key used
  exact List.contains_iff_mem.mp (List.all_eq_true.mp
    (List.all_eq_true.mp receipt.contained entry member) key used)

theorem Receipt.same_operations (_receipt : Receipt children implementation) :
    children.ops = implementation.body.ops :=
  SystemPathReification.unique children.exact implementation.body.reifies

#verify_clean check
#verify_clean Receipt.services_at
#verify_clean Receipt.prefix_separation
#verify_clean Receipt.footprint
#verify_clean Receipt.same_operations
end FormalRV.QParamSpecSys.GuardedBoundaryParents
