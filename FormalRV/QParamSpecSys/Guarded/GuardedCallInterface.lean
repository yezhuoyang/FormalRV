import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths
import FormalRV.QParamSpecSys.Services.AlternativeServices
import FormalRV.QParamSpecSys.CallLeases.CallMemoryReturn

/-! One opaque quantum/private/service interface for every branch of a gadget.
Borrowed inputs include unused ports in a skipped branch. Canonical local lifetime/protocol runs
retain their exact returns, while existing call-frame snapshots enforce the complete reservation.
No new physical resource interpreter is introduced. -/
namespace FormalRV.QParamSpecSys.GuardedCallInterface
open FormalRV.System.SysProg Lifetimes GadgetServices SystemInstrumentPaths
open CallLifetimeContract CallMemoryRefinement
set_option autoImplicit false

structure Interface where
  reservation : Reservation
  ordered : reservation.startNs ≤ reservation.finishNs
  borrowed : List Key
  privateKeys : List Key
  privateSlots : Nat

def Interface.footprint (interface : Interface) : List Key :=
  interface.borrowed ++ interface.privateKeys

def Interface.summary (interface : Interface) (outputs : List Lease) : CallMemory.Summary :=
  ⟨interface.reservation.startNs, interface.reservation.finishNs, interface.borrowed,
    interface.privateKeys, interface.privateSlots, outputs⟩

/-- A callee proves actual operations under the whole borrowed interface, including idle ports.
The caller receives those same ports and private slots for the full interval on every outcome. -/
structure Implementation (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (interface : Interface)
    (protocol : Protocol.State) (events : List SystemInstrumentTrace.Event) where
  body : LocalImplementation timing env (initial interface.borrowed) protocol
    (interface.borrowed.length + interface.privateSlots) events
  services : GadgetServices.check timing env extra interface.reservation body.ops = true
  footprint : body.ops.all (fun op ↦ (LifetimeFrame.touched env op).all
    (fun key ↦ interface.footprint.contains key)) = true
  noBorrowedRelease : body.ops.all (fun op ↦ (releasedKeys env op).all
    (fun key ↦ !interface.borrowed.contains key)) = true
  validReturn : (interface.summary
    (retained interface.borrowed body.execution.memoryAfter)).valid = true

variable {timing : SysParams} {env : String → Nat}
  {extra : MachineContract.Axis → SysOp → Nat} {interface : Interface}
  {protocol : Protocol.State} {events : List SystemInstrumentTrace.Event}

def Implementation.summary
    (implementation : Implementation timing env extra interface protocol events) :
    CallMemory.Summary :=
  interface.summary (retained interface.borrowed implementation.body.execution.memoryAfter)

def Implementation.group
    (implementation : Implementation timing env extra interface protocol events) :
    CertifiedGroup timing env extra :=
  ⟨interface.reservation, implementation.body.ops, implementation.services⟩

theorem borrowed_unique
    (implementation : Implementation timing env extra interface protocol events) :
    interface.borrowed.Nodup := by
  have valid := implementation.validReturn
  simp only [Interface.summary, CallMemory.Summary.valid, Bool.and_eq_true,
    unique, decide_eq_true_eq] at valid
  tauto

theorem prefix_borrowed_present
    (implementation : Implementation timing env extra interface protocol events)
    {front rest : List SysOp} {middle : Ledger}
    (partition : implementation.body.ops = front ++ rest)
    (ran : run timing env front (initial interface.borrowed) = some middle) :
    interface.borrowed ⊆ middle.live.map Lease.key := by
  intro key member
  apply CallBorrowedPreservation.run_preserves_key ran
    (by simpa only [initial, List.map_map, Function.comp_def, List.map_id'] using member)
  intro op inFront released
  have inBody : op ∈ implementation.body.ops := partition ▸ List.mem_append_left rest inFront
  have absent := List.all_eq_true.mp
    (List.all_eq_true.mp implementation.noBorrowedRelease op inBody) key released
  have notMember : key ∉ interface.borrowed := by simpa using absent
  exact notMember member

/-- Every actual local prefix instantiates the existing caller/physical ownership relation. -/
def Implementation.snapshot
    (implementation : Implementation timing env extra interface protocol events) (id : Nat)
    {front rest : List SysOp} {middle : Ledger}
    (partition : implementation.body.ops = front ++ rest)
    (ran : run timing env front (initial interface.borrowed) = some middle) : LocalSnapshot := by
  let final := implementation.body.execution.memoryAfter
  have tail : run timing env (front ++ rest) (initial interface.borrowed) = some final := by
    rw [← partition]
    exact implementation.body.execution.lifetime
  rw [run_append, ran, Option.bind_some] at tail
  have peak := (run_peak_mono tail).trans implementation.body.execution.peakBound
  have present := prefix_borrowed_present implementation partition ran
  have distinct := borrowed_unique implementation
  have privateBound := CallBorrowedPreservation.private_length_bound interface.borrowed middle
    (interface.borrowed.length + interface.privateSlots) distinct present
    ((run_live_le_peak (initial_live_le_peak _) ran).trans peak)
  refine ⟨id, implementation.summary, middle, ?_, peak, distinct, ?_, present⟩
  · simpa only [Nat.add_sub_cancel_left] using privateBound
  · exact run_unique (initial_unique _
      (by simpa only [unique, decide_eq_true_eq] using distinct)) ran

theorem output_ready
    (implementation : Implementation timing env extra interface protocol events)
    (output : Lease) (member : output ∈ implementation.summary.outputs) :
    output.busyUntil ≤ interface.reservation.finishNs := by
  have valid := implementation.validReturn
  change implementation.summary.valid = true at valid
  simp only [CallMemory.Summary.valid, Bool.and_eq_true] at valid
  have ready : implementation.summary.outputs.all (fun lease ↦
      implementation.summary.privateKeys.contains lease.key &&
      decide (lease.busyUntil ≤ implementation.summary.finish)) = true := by tauto
  have each := List.all_eq_true.mp ready output member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at each
  exact each.2

/-- Return evidence is the actual callee ledger; optional outputs are never unioned. -/
theorem finished
    (implementation : Implementation timing env extra interface protocol events) (id : Nat) :
    CallMemoryReturn.Finished (implementation.snapshot id
      (front := implementation.body.ops) (rest := []) (by simp)
      implementation.body.execution.lifetime) := by
  exact ⟨rfl, fun output member ↦ output_ready implementation output member⟩

theorem touched_is_reserved
    (implementation : Implementation timing env extra interface protocol events)
    (op : SysOp) (member : op ∈ implementation.body.ops) (key : Key)
    (touched : key ∈ LifetimeFrame.touched env op) :
    key ∈ implementation.summary.footprint := by
  exact List.contains_iff_mem.mp (List.all_eq_true.mp
    (List.all_eq_true.mp implementation.footprint op member) key touched)

structure Family (α : Type*) (timing : SysParams) (env : String → Nat)
    (extra : MachineContract.Axis → SysOp → Nat) (protocol : Protocol.State) where
  interface : Interface
  events : α → List SystemInstrumentTrace.Event
  implementation : ∀ choice, Implementation timing env extra interface protocol (events choice)

/-- The canonical alternative-service theorem now uses the same implementations as memory. -/
def Family.services {α : Type*} (family : Family α timing env extra protocol) :
    AlternativeServices.Family α timing env extra where
  envelope := family.interface.reservation
  ordered := family.interface.ordered
  implementation := fun choice ↦ (family.implementation choice).group
  inside := fun _ ↦ ⟨Nat.le_refl _, Nat.le_refl _⟩
  profile := fun _ _ ↦ Nat.le_refl _

theorem services_same_operations {α : Type*}
    (family : Family α timing env extra protocol) (choice : α) :
    (family.services.select choice).ops = (family.implementation choice).body.ops := rfl

theorem branch_independent_interface {α : Type*}
    (family : Family α timing env extra protocol) (a b : α) :
    (family.implementation a).summary.footprint = (family.implementation b).summary.footprint ∧
    (family.implementation a).summary.privateSlots =
      (family.implementation b).summary.privateSlots ∧
    (family.implementation a).group.reservation = (family.implementation b).group.reservation :=
  ⟨rfl, rfl, rfl⟩

#verify_clean Implementation.group
#verify_clean borrowed_unique
#verify_clean prefix_borrowed_present
#verify_clean Implementation.snapshot
#verify_clean output_ready
#verify_clean finished
#verify_clean touched_is_reserved
#verify_clean Family.services
#verify_clean services_same_operations
#verify_clean branch_independent_interface
end FormalRV.QParamSpecSys.GuardedCallInterface
