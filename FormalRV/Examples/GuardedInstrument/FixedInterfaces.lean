import FormalRV.Examples.GuardedInstrument.DynamicPaths
import FormalRV.QParamSpecSys.Guarded.GuardedCallInterface

/-! A skipped gadget keeps its borrowed ports or private reservation. These local contracts
use the actual parsed wrapper branches, canonical scoped expansion, and declared service costs.
Local classical input c[0] is an explicit decoded caller input;
no whole-program input is invented. -/
namespace FormalRV.Examples.GuardedInstrument.FixedInterfaces
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open Lifetimes SystemInstrumentPaths GuardedCallInterface GadgetServices
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_def borrowedSource from "FormalRV/Examples/GuardedInstrument/guard_loop_calls.sysprog"
sys_def privateSource from "FormalRV/Examples/GuardedInstrument/guard_private_calls.sysprog"
sys_contract_fields borrowedFields "spec" from
  "FormalRV/Examples/GuardedInstrument/guard_loop_calls.sysprog"
sys_contract_fields privateFields "spec" from
  "FormalRV/Examples/GuardedInstrument/guard_private_calls.sysprog"

def timing := DynamicPaths.FF.timing
def env : String → Nat := Materialize.envOf []
def extra : MachineContract.Axis → SysOp → Nat := fun _ _ ↦ 0
def input := Protocol.initial [(.c, 0)]

def interface (isPrivate : Bool) : Interface where
  reservation := ⟨2500, if isPrivate then 4000 else 3000,
    ⟨if isPrivate then 0 else 1, 0, 0, 4, 0, if isPrivate then 1 else 0⟩⟩
  ordered := by cases isPrivate <;> decide +kernel
  borrowed := if isPrivate then [] else [(.data, 0)]
  privateKeys := if isPrivate then [(.anc, 0)] else []
  privateSlots := if isPrivate then 1 else 0

def frame : SysOp := SystemGuardRead.operation [⟨.lit 0, .lit 0, .c⟩] ⟨.lit 2500, .ns⟩
def gate : SysOp :=
  { kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 2750, .ns⟩ }
def prepare : SysOp :=
  { kind := .requestAncilla (.lit 1), qubits := [⟨.anc, .lit 0, none, none⟩],
    startAt := ⟨.lit 2750, .ns⟩ }
def retire : SysOp := { prepare with kind := .releaseAncilla (.lit 1), startAt := ⟨.lit 3750, .ns⟩ }
def ops (isPrivate chosen : Bool) :=
  [frame] ++ if chosen then (if isPrivate then [prepare, retire] else [gate]) else []
def events (isPrivate chosen : Bool) :=
  (ops isPrivate chosen).map (fun op ↦ (⟨env, 0, op⟩ : SystemInstrumentTrace.Event))

def implementation (isPrivate chosen : Bool) :
    Implementation timing env extra (interface isPrivate) input (events isPrivate chosen) where
  body := {
    ops := ops isPrivate chosen
    reifies := by
      cases isPrivate <;> cases chosen <;>
        exact reifies_map [] 0 _ (by decide +kernel)
    execution := {
      memoryAfter := (Lifetimes.run timing env (ops isPrivate chosen)
        (Lifetimes.initial (interface isPrivate).borrowed)).getD (Lifetimes.initial [])
      protocolAfter := (Protocol.run timing env (ops isPrivate chosen) input).getD input
      lifetime := by cases isPrivate <;> cases chosen <;> decide +kernel
      protocol := by cases isPrivate <;> cases chosen <;> decide +kernel
      peakBound := by cases isPrivate <;> cases chosen <;> decide +kernel } }
  services := by cases isPrivate <;> cases chosen <;> decide +kernel
  footprint := by cases isPrivate <;> cases chosen <;> decide +kernel
  noBorrowedRelease := by cases isPrivate <;> cases chosen <;> decide +kernel
  validReturn := by cases isPrivate <;> cases chosen <;> decide +kernel

def family (isPrivate : Bool) : Family Bool timing env extra input where
  interface := interface isPrivate
  events := events isPrivate
  implementation := implementation isPrivate

def sourceChoice (isPrivate chosen : Bool) : SysProg :=
  let source := if isPrivate then privateSource else borrowedSource
  match (source.gadgets.get ⟨1, by cases isPrivate <;> decide +kernel⟩).body with
  | .seq first (.guard _ body) => if chosen then .seq first body else first
  | _ => .skip

theorem source_instantiation (isPrivate chosen : Bool) :
    Materialize.expand (if isPrivate then privateSource.gadgets else borrowedSource.gadgets)
      [] 4 [("q", 0)] ["wrapper"] 2500 (sourceChoice isPrivate chosen) =
      some (ops isPrivate chosen) := by cases isPrivate <;> cases chosen <;> decide +kernel

theorem authored_interface (isPrivate : Bool) :
    GadgetServiceSpec.readProfile (if isPrivate then privateFields else borrowedFields) "wrapper" =
      some (interface isPrivate).reservation.profile ∧
    AuthoredResourceSpec.readBudget (if isPrivate then privateFields else borrowedFields)
      "wrapper_" = some ⟨(interface isPrivate).borrowed.length +
        (interface isPrivate).privateSlots,
        (interface isPrivate).reservation.finishNs -
          (interface isPrivate).reservation.startNs⟩ := by
  cases isPrivate <;> decide +kernel

theorem skipped_still_borrows :
    CallLifetimeContract.borrowed env (ops false false) = [] ∧
    (implementation false false).summary.borrowed = [(.data, 0)] := by decide +kernel

theorem skipped_still_reserves_private :
    (implementation true false).body.execution.memoryAfter.peak = 0 ∧
    (implementation true false).summary.privateSlots = 1 ∧
    (implementation true true).summary.privateSlots = 1 := by decide +kernel

theorem every_branch_finishes (isPrivate chosen : Bool) :
    CallMemoryReturn.Finished ((implementation isPrivate chosen).snapshot 0
      (front := ops isPrivate chosen) (rest := []) (by simp [implementation])
      (implementation isPrivate chosen).body.execution.lifetime) :=
  GuardedCallInterface.finished (implementation isPrivate chosen) 0

theorem borrowed_alias_rejected (a b : Bool) :
    (CallMemory.certify timing env
      [.call (implementation false a).summary, .call (implementation false b).summary]
      [(.data, 0)]).isSome = false := by cases a <;> cases b <;> decide +kernel

theorem separate_interfaces_fit_memory (a b : Bool) :
    (CallMemory.certify timing env
      [.call (implementation false a).summary, .call (implementation true b).summary]
      [(.data, 0)]).isSome = true := by cases a <;> cases b <;> decide +kernel

def supply : MachineContract.Supply :=
  { DynamicPaths.FF.supply with qubits := 2, classicalBitsPerUs := 8 }

theorem separate_interfaces_fit_services (a b : Bool) :
    ReservationAdmission.fits [(family false).services.select a, (family true).services.select b]
      (MachineContract.capacity supply) = true := by cases a <;> cases b <;> decide +kernel

theorem every_parallel_choice_machine (a b : Bool) :
    MachineContract.check timing env supply 2 (ops false a ++ ops true b) extra = true := by
  apply AlternativeServices.machine_all_choices (fun isPrivate ↦ (family isPrivate).services)
    [false, true] (fun _ ↦ false) (fun isPrivate ↦ if isPrivate then b else a) supply
    (by decide +kernel) (ops false a ++ ops true b)
    (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.Perm.refl _) 2 (by decide +kernel)
  cases a <;> cases b <;> decide +kernel

theorem insufficient_parallel_bandwidth_refused :
    ReservationAdmission.fits [(family false).services.select false,
      (family true).services.select false] (MachineContract.capacity DynamicPaths.FF.supply) =
      false := by decide +kernel

theorem skipped_bandwidth_still_reserved :
    (implementation false false).group.reservation.load .classical 2900 = 4 ∧
    (implementation true false).group.reservation.load .ancilla 3900 = 1 := by decide +kernel

theorem skipped_private_slot_cannot_be_reused :
    (CallMemory.certify timing env
      [.call (implementation true false).summary,
       .primitive { prepare with startAt := ⟨.lit 3000, .ns⟩ }]
      [(.data, 0)]).isSome = false := by decide +kernel

#verify_clean implementation
#verify_clean family
#verify_clean source_instantiation
#verify_clean authored_interface
#verify_clean skipped_still_borrows
#verify_clean skipped_still_reserves_private
#verify_clean every_branch_finishes
#verify_clean borrowed_alias_rejected
#verify_clean separate_interfaces_fit_memory
#verify_clean separate_interfaces_fit_services
#verify_clean every_parallel_choice_machine
#verify_clean insufficient_parallel_bandwidth_refused
#verify_clean skipped_bandwidth_still_reserved
#verify_clean skipped_private_slot_cannot_be_reused
end FormalRV.Examples.GuardedInstrument.FixedInterfaces
