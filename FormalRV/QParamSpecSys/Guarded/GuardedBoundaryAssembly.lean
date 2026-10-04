import FormalRV.QParamSpecSys.Guarded.GuardedNamedInterface
import FormalRV.QParamSpecSys.CallLeases.CallMemorySeparation

/-! Compose guarded implementations at their full opaque boundaries. The existing CallMemory
ledger admits overlap only for disjoint footprints with enough private space; existing service
admission sums all six declared profiles. Callee bodies are never rerun by boundary admission.
Physical/protocol execution and quantum/source correctness remain independent obligations.
-/
namespace FormalRV.QParamSpecSys.GuardedBoundaryAssembly
open FormalRV.System.SysProg Materialize SystemInstrumentPaths SystemInstrumentTrace
open GuardedCallInterface GadgetServices
set_option autoImplicit false

inductive Entry (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) where
  | primitive (op : SysOp)
  | call {interface : Interface} {protocol : Protocol.State} {trace : List Event}
      (implementation : Implementation timing env extra interface protocol trace)

variable {timing : SysParams} {env : String → Nat}
  {extra : MachineContract.Axis → SysOp → Nat}

def Entry.group : Entry timing env extra → CertifiedGroup timing env extra
  | .primitive op => PrimitiveServiceGroups.group timing env extra op
  | .call implementation => implementation.group

def Entry.action : Entry timing env extra → CallMemory.Action
  | .primitive op => .primitive op
  | .call implementation => .call implementation.summary

structure Block (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (trace : List Event) where
  entries : List (Entry timing env extra)
  reifies : Reifies trace (entries.flatMap (fun entry ↦ entry.group.ops))

def Block.groups {trace : List Event} (block : Block timing env extra trace) :=
  block.entries.map Entry.group

def Block.actions {trace : List Event} (block : Block timing env extra trace) :=
  block.entries.map Entry.action

def Block.ops {trace : List Event} (block : Block timing env extra trace) :=
  block.groups.flatMap CertifiedGroup.ops

theorem Block.exact {trace : List Event} (block : Block timing env extra trace) :
    Reifies trace block.ops := by
  simpa only [Block.ops, Block.groups, List.flatMap_map] using block.reifies

def empty : Block timing env extra [] := ⟨[], .nil⟩

def primitive (bindings : Bindings) (offset : Nat) (op : SysOp)
    (closed : opClosed bindings op = true) :
    Block timing env extra [⟨envOf bindings, offset, op⟩] :=
  ⟨[.primitive (instantiateOp bindings offset op)], .cons closed .nil⟩

def call {interface : Interface} {protocol : Protocol.State} {trace : List Event}
    (implementation : Implementation timing env extra interface protocol trace) :
    Block timing env extra trace := ⟨[.call implementation], by
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Entry.group,
        Implementation.group] using implementation.body.reifies⟩

def Block.seq {a b : List Event} (first : Block timing env extra a)
    (second : Block timing env extra b) : Block timing env extra (a ++ b) :=
  ⟨first.entries ++ second.entries, by
    simpa only [List.flatMap_append] using reifies_append first.reifies second.reifies⟩

abbrev Contract (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (allowed : Language) : Prop :=
  ∀ trace, allowed trace → Nonempty (Block timing env extra trace)

/-- A source call has one fixed opaque interface, not an arbitrary flattened block.
Actual returned leases vary by path only within the declared return-count contract. -/
structure Callee (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (allowed : Language) where
  interface : Interface
  returned : Nat
  implementations : ∀ trace, allowed trace →
    ∃ protocol, ∃ implementation : Implementation timing env extra interface protocol trace,
      implementation.summary.outputs.length = returned

theorem Callee.contract {allowed : Language} (callee : Callee timing env extra allowed) :
    Contract timing env extra allowed := by
  intro trace permitted
  obtain ⟨protocol, implementation, _⟩ := callee.implementations trace permitted
  exact ⟨call implementation⟩

theorem sequence {a b : Language} (first : Contract timing env extra a)
    (second : Contract timing env extra b) : Contract timing env extra (append a b) := by
  rintro trace ⟨left, right, allowedLeft, allowedRight, rfl⟩
  obtain ⟨left⟩ := first _ allowedLeft
  obtain ⟨right⟩ := second _ allowedRight
  exact ⟨left.seq right⟩

theorem guarded {allowed : Language} (body : Contract timing env extra allowed) :
    Contract timing env extra (fun trace ↦ trace = [] ∨ allowed trace) := by
  rintro trace (rfl | taken)
  · exact ⟨empty⟩
  · exact body trace taken

theorem repeated (allowed : Nat → Language)
    (localProof : ∀ i, Contract timing env extra (allowed i)) (indices : List Nat) :
    Contract timing env extra (trips allowed indices) := by
  induction indices with
  | nil => rintro trace rfl; exact ⟨empty⟩
  | cons i rest ih => exact sequence (localProof i) ih

/-- Only immediate callees appear here. Their private internal allocation traffic is certified
by their own implementations, while the caller reserves each complete interface once. -/
structure Admission {trace : List Event} (block : Block timing env extra trace)
    (inputs : List Lifetimes.Key) (supply : MachineContract.Supply) (bound finish : Nat) where
  memory : CallMemory.Certificate timing env block.actions inputs
  peak : memory.final.peak ≤ bound
  qubits : bound ≤ supply.qubits
  services : ReservationAdmission.fits block.groups (MachineContract.capacity supply) = true
  windows : block.groups.all (fun group ↦ decide (group.reservation.finishNs ≤ finish)) = true

def admit {trace : List Event} (block : Block timing env extra trace)
    (inputs : List Lifetimes.Key) (supply : MachineContract.Supply) (bound finish : Nat) :
    Option (Admission block inputs supply bound finish) := do
  let memory ← CallMemory.certify timing env block.actions inputs
  if peak : memory.final.peak ≤ bound then
    if qubits : bound ≤ supply.qubits then
      if swept : ServiceSweepAdmission.caller block.groups (MachineContract.capacity supply) = true then
        if windows : block.groups.all (fun group ↦ decide (group.reservation.finishNs ≤ finish)) = true then
          return ⟨memory, peak, qubits,
            by simpa only [ServiceSweepAdmission.caller_eq] using swept, windows⟩
        else none
      else none
    else none
  else none

theorem Admission.services_at {trace : List Event} {block : Block timing env extra trace}
    {inputs : List Lifetimes.Key} {supply : MachineContract.Supply} {bound finish : Nat}
    (admission : Admission block inputs supply bound finish) (axis : MachineContract.Axis)
    (time : Nat) : GadgetServices.load block.groups axis time ≤ MachineContract.capacity supply axis :=
  ReservationAdmission.fits_sound admission.services axis time

theorem Admission.prefix_space {trace : List Event} {block : Block timing env extra trace}
    {inputs : List Lifetimes.Key} {supply : MachineContract.Supply} {bound finish : Nat}
    (admission : Admission block inputs supply bound finish)
    {front rest : List CallMemory.Event}
    (partition : CallMemory.events env block.actions = front ++ rest) :
    ∃ middle, CallMemory.run timing env front (CallMemory.initial inputs) = some middle ∧
      CallMemory.demand middle ≤ supply.qubits := by
  obtain ⟨middle, ran, peak⟩ := admission.memory.prefix_exists partition
  exact ⟨middle, ran, peak.trans (admission.peak.trans admission.qubits)⟩

/-- The full reservation, including unused ports and idle private slots, is exported unchanged. -/
theorem call_boundaries {interface : Interface} {protocol : Protocol.State} {trace : List Event}
    (implementation : Implementation timing env extra interface protocol trace) :
    (call implementation).groups = [implementation.group] ∧
    (call implementation).actions = [.call implementation.summary] ∧
    implementation.summary.borrowed = interface.borrowed ∧
    implementation.summary.privateSlots = interface.privateSlots := ⟨rfl, rfl, rfl, rfl⟩

#verify_clean Block.exact
#verify_clean primitive
#verify_clean call
#verify_clean Block.seq
#verify_clean Callee.contract
#verify_clean sequence
#verify_clean guarded
#verify_clean repeated
#verify_clean admit
#verify_clean Admission.services_at
#verify_clean Admission.prefix_space
#verify_clean call_boundaries
end FormalRV.QParamSpecSys.GuardedBoundaryAssembly
