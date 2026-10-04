import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.Services.GadgetServiceComposition

namespace FormalRV.Examples.GadgetServices
open QParamSpecSys FormalRV.System.SysProg
open QParamSpecSys.GadgetServices
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace disjoint
sys_certify_scheduled_resources from "FormalRV/Examples/GadgetServices/disjoint.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 600 := by
  decide +kernel
def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def c1 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 1] ⟨.lit 500, .ns⟩).get (by decide +kernel)
def groups := [c0.services.group, c1.services.group]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    load groups axis time ≤ MachineContract.capacity supply axis := by
  have r0 : c0.services.group.reservation = ⟨0, 1000, ⟨1, 0, 0, 0, 0, 0⟩⟩ := by decide +kernel
  have r1 : c1.services.group.reservation = ⟨500, 1500, ⟨1, 0, 0, 0, 0, 0⟩⟩ := by decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [load, groups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r0, r1, machine]
  cases axis <;> simp [Reservation.load, Profile.capacity, MachineContract.capacity] <;>
    split_ifs <;> omega
theorem composed_machine_check :
    MachineContract.check timing program.env supply 2 ops
      (VerifiedResources.factoryDemand factories) = true := by
  apply machine_check_of_reservations groups (by decide +kernel) supply full_reservations_fit
  · decide +kernel
  · decide +kernel
#verify_clean hand_observation
#verify_clean full_reservations_fit
#verify_clean composed_machine_check
theorem one_slot_is_insufficient : load groups .gates 500 = 2 := by decide +kernel
#verify_clean one_slot_is_insufficient
theorem first_call_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩) c0.ops := c0.source
#verify_clean first_call_source
end disjoint

namespace sequential
sys_certify_scheduled_resources from "FormalRV/Examples/GadgetServices/sequential.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 1 1100 := by
  decide +kernel
def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def c1 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 0] ⟨.lit 1000, .ns⟩).get (by decide +kernel)
def groups := [c0.services.group, c1.services.group]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    load groups axis time ≤ MachineContract.capacity supply axis := by
  have r0 : c0.services.group.reservation = ⟨0, 1000, ⟨1, 0, 0, 0, 0, 0⟩⟩ := by decide +kernel
  have r1 : c1.services.group.reservation = ⟨1000, 2000, ⟨1, 0, 0, 0, 0, 0⟩⟩ := by decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [load, groups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r0, r1, machine]
  cases axis <;> simp [Reservation.load, Profile.capacity, MachineContract.capacity] <;>
    split_ifs <;> omega
theorem composed_machine_check :
    MachineContract.check timing program.env supply 1 ops
      (VerifiedResources.factoryDemand factories) = true := by
  apply machine_check_of_reservations groups (by decide +kernel) supply full_reservations_fit
  · decide +kernel
  · decide +kernel
#verify_clean hand_observation
#verify_clean full_reservations_fit
#verify_clean composed_machine_check
theorem first_call_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩) c0.ops := c0.source
#verify_clean first_call_source
end sequential

namespace nested
sys_certify_scheduled_resources from "FormalRV/Examples/GadgetServices/nested.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 600 := by
  decide +kernel
def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def c1 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 1] ⟨.lit 500, .ns⟩).get (by decide +kernel)
def children := [c0.services.group, c1.services.group]
def parent : Reservation := ⟨0, 1500,
  (GadgetServiceSpec.readProfile specFields "outer").get (by decide +kernel)⟩
theorem children_fit (axis : MachineContract.Axis) (time : Nat) :
    load children axis time ≤ parent.load axis time := by
  have r0 : c0.services.group.reservation = ⟨0, 1000, ⟨1, 0, 0, 0, 0, 0⟩⟩ := by decide +kernel
  have r1 : c1.services.group.reservation = ⟨500, 1500, ⟨1, 0, 0, 0, 0, 0⟩⟩ := by decide +kernel
  have pr : parent = ⟨0, 1500, ⟨2, 0, 0, 0, 0, 0⟩⟩ := by decide +kernel
  simp only [load, children, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r0, r1, pr]
  cases axis <;> simp [Reservation.load, Profile.capacity, MachineContract.capacity] <;>
    split_ifs <;> omega
def parentGroup := composeWithin children parent (by decide +kernel)
  (by decide +kernel) children_fit
theorem root_call_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "outer" [] ⟨.lit 0, .ns⟩) parentGroup.ops := by
  apply Materialize.expand_sound (fuel := 64)
  decide +kernel
#verify_clean root_call_source

def groups := [parentGroup]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    load groups axis time ≤ MachineContract.capacity supply axis := by
  have declared : parentGroup.reservation = ⟨0, 1500, ⟨2, 0, 0, 0, 0, 0⟩⟩ := by
    decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [load, groups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    declared, machine]
  cases axis <;> simp [Reservation.load, Profile.capacity, MachineContract.capacity] <;>
    split_ifs <;> omega
#verify_clean children_fit
theorem composed_machine_check :
    MachineContract.check timing program.env supply 2 ops
      (VerifiedResources.factoryDemand factories) = true := by
  apply machine_check_of_reservations groups (by decide +kernel) supply full_reservations_fit
  · decide +kernel
  · decide +kernel
#verify_clean hand_observation
#verify_clean full_reservations_fit
#verify_clean composed_machine_check
theorem first_call_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩) c0.ops := c0.source
#verify_clean first_call_source
end nested

namespace private_calls
sys_certify_scheduled_resources from "FormalRV/Examples/GadgetServices/private_calls.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1100 := by
  decide +kernel
def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def c1 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 2] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def groups := [c0.services.group, c1.services.group]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    load groups axis time ≤ MachineContract.capacity supply axis := by
  have r0 : c0.services.group.reservation = ⟨0, 1100, ⟨1, 0, 0, 0, 0, 2⟩⟩ := by decide +kernel
  have r1 : c1.services.group.reservation = ⟨0, 1100, ⟨1, 0, 0, 0, 0, 2⟩⟩ := by decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [load, groups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r0, r1, machine]
  cases axis <;> simp [Reservation.load, Profile.capacity, MachineContract.capacity] <;>
    split_ifs <;> omega
theorem composed_machine_check :
    MachineContract.check timing program.env supply 4 ops
      (VerifiedResources.factoryDemand factories) = true := by
  apply machine_check_of_reservations groups (by decide +kernel) supply full_reservations_fit
  · decide +kernel
  · decide +kernel
#verify_clean hand_observation
#verify_clean full_reservations_fit
#verify_clean composed_machine_check
theorem first_call_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "preparePair" [.lit 0] ⟨.lit 0, .ns⟩) c0.ops := c0.source
#verify_clean first_call_source
end private_calls

namespace factory
sys_certify_scheduled_resources from "FormalRV/Examples/GadgetServices/factory.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 6000 := by
  decide +kernel
def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "makeState" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def groups := [c0.services.group]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    load groups axis time ≤ MachineContract.capacity supply axis := by
  have r0 : c0.services.group.reservation = ⟨0, 6000, ⟨1, 1, 1, 1, 1, 1⟩⟩ := by decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [load, groups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, r0, machine]
  cases axis <;> simp [Reservation.load, Profile.capacity, MachineContract.capacity] <;>
    split_ifs <;> omega
theorem composed_machine_check :
    MachineContract.check timing program.env supply 3 ops
      (VerifiedResources.factoryDemand factories) = true := by
  apply machine_check_of_reservations groups (by decide +kernel) supply full_reservations_fit
  · decide +kernel
  · decide +kernel
#verify_clean hand_observation
#verify_clean full_reservations_fit
#verify_clean composed_machine_check
theorem first_call_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "makeState" [.lit 0] ⟨.lit 0, .ns⟩) c0.ops := c0.source
#verify_clean first_call_source
end factory

end FormalRV.Examples.GadgetServices
