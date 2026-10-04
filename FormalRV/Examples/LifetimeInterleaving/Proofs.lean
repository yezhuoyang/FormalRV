import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.Execution.LifetimeInterleaving

namespace FormalRV.Examples.LifetimeInterleaving
open QParamSpecSys FormalRV.System.SysProg
open QParamSpecSys.LifetimeInterleaving
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace private_parallel
sys_certify_scheduled_resources from
  "FormalRV/Examples/LifetimeInterleaving/private_parallel.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1100 := by
  decide +kernel

def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def c1 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 2] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def leftInitial := Lifetimes.initial []
def rightInitial := Lifetimes.initial []
def globalInitial := Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))
def leftFoot : List Lifetimes.Key := [(.anc, 0), (.anc, 1)]
def rightFoot : List Lifetimes.Key := [(.anc, 2), (.anc, 3)]
def leftFinal := (Lifetimes.run timing program.env c0.ops leftInitial).get (by decide +kernel)
def rightFinal := (Lifetimes.run timing program.env c1.ops rightInitial).get (by decide +kernel)

theorem local_runs : Lifetimes.run timing program.env c0.ops leftInitial = some leftFinal ∧
    Lifetimes.run timing program.env c1.ops rightInitial = some rightFinal := by decide +kernel
theorem local_peaks : leftFinal.peak = 2 ∧ rightFinal.peak = 2 := by decide +kernel
theorem declared_local_budgets :
    AuthoredResourceSpec.readBudget specFields "preparePair_" = some ⟨2, 1100⟩ ∧
    AuthoredResourceSpec.readBudget specFields "preparePair_" = some ⟨2, 1100⟩ := by decide +kernel
theorem disjoint_footprints : List.Disjoint leftFoot rightFoot := by
  simp [leftFoot, rightFoot]

theorem source_weave : Weave c0.ops c1.ops ops := by
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  exact Weave.nil

theorem composed_run : ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
    result.live.Perm (leftFinal.live ++ rightFinal.live) ∧ result.peak ≤ 4 := by
  apply run_weave disjoint_footprints source_weave local_runs.1 local_runs.2
  · unfold covers; decide +kernel
  · unfold covers; decide +kernel
  · unfold within; decide +kernel
  · unfold within; decide +kernel
  · exact Lifetimes.initial_live_le_peak _
  · exact Lifetimes.initial_live_le_peak _
  · decide +kernel
  · decide +kernel
  · rw [local_peaks.1, local_peaks.2]
  · decide +kernel

theorem every_prefix {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front globalInitial = some middle) :
    middle.live.length ≤ 4 ∧ (middle.live.map Lifetimes.Lease.key).Nodup := by
  obtain ⟨result, whole, _, bound⟩ := composed_run
  have allRun : Lifetimes.run timing program.env (front ++ rest) globalInitial = some result := by
    rw [← split]; exact whole
  exact ⟨(Lifetimes.prefix_live_le_final_peak (Lifetimes.initial_live_le_peak _) ran allRun).trans
    bound, Lifetimes.run_unique (by decide +kernel) ran⟩

def groups := [c0.services.group, c1.services.group]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load groups axis time ≤ MachineContract.capacity supply axis := by
  have r0 : c0.services.group.reservation = ⟨0, 1100, ⟨1, 0, 0, 0, 0, 2⟩⟩ := by decide +kernel
  have r1 : c1.services.group.reservation = ⟨0, 1100, ⟨1, 0, 0, 0, 0, 2⟩⟩ := by decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [GadgetServices.load, groups, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, r0, r1, machine]
  cases axis <;> simp [GadgetServices.Reservation.load, GadgetServices.Profile.capacity,
    MachineContract.capacity] <;> split_ifs <;> omega

theorem composed_machine_admission :
    ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
      MachineContract.check timing program.env supply result.peak ops
        (VerifiedResources.factoryDemand factories) = true := by
  obtain ⟨result, ran, _, bound⟩ := composed_run
  refine ⟨result, ran, ?_⟩
  have accounting : groups.flatMap GadgetServices.CertifiedGroup.ops = c0.ops ++ c1.ops := by
    decide +kernel
  have accounted : ops.Perm (groups.flatMap GadgetServices.CertifiedGroup.ops) := by
    rw [accounting]
    exact source_weave.perm.symm
  exact GadgetServices.machine_check_of_reservations groups accounted supply full_reservations_fit
    result.peak (bound.trans (by decide +kernel : 4 ≤ supply.qubits)) (by decide +kernel)

#verify_clean hand_observation
#verify_clean local_runs
#verify_clean local_peaks
#verify_clean declared_local_budgets
#verify_clean disjoint_footprints
#verify_clean source_weave
#verify_clean composed_run
#verify_clean every_prefix
#verify_clean full_reservations_fit
#verify_clean composed_machine_admission
end private_parallel

namespace private_staggered
sys_certify_scheduled_resources from
  "FormalRV/Examples/LifetimeInterleaving/private_staggered.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 1600 := by
  decide +kernel

def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def c1 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 2] ⟨.lit 500, .ns⟩).get (by decide +kernel)
def leftInitial := Lifetimes.initial []
def rightInitial := Lifetimes.initial []
def globalInitial := Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))
def leftFoot : List Lifetimes.Key := [(.anc, 0), (.anc, 1)]
def rightFoot : List Lifetimes.Key := [(.anc, 2), (.anc, 3)]
def leftFinal := (Lifetimes.run timing program.env c0.ops leftInitial).get (by decide +kernel)
def rightFinal := (Lifetimes.run timing program.env c1.ops rightInitial).get (by decide +kernel)

theorem local_runs : Lifetimes.run timing program.env c0.ops leftInitial = some leftFinal ∧
    Lifetimes.run timing program.env c1.ops rightInitial = some rightFinal := by decide +kernel
theorem local_peaks : leftFinal.peak = 2 ∧ rightFinal.peak = 2 := by decide +kernel
theorem declared_local_budgets :
    AuthoredResourceSpec.readBudget specFields "preparePair_" = some ⟨2, 1100⟩ ∧
    AuthoredResourceSpec.readBudget specFields "preparePair_" = some ⟨2, 1100⟩ := by decide +kernel
theorem disjoint_footprints : List.Disjoint leftFoot rightFoot := by
  simp [leftFoot, rightFoot]

theorem source_weave : Weave c0.ops c1.ops ops := by
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  refine Weave.left _ ?_
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  refine Weave.right _ ?_
  exact Weave.nil

theorem composed_run : ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
    result.live.Perm (leftFinal.live ++ rightFinal.live) ∧ result.peak ≤ 4 := by
  apply run_weave disjoint_footprints source_weave local_runs.1 local_runs.2
  · unfold covers; decide +kernel
  · unfold covers; decide +kernel
  · unfold within; decide +kernel
  · unfold within; decide +kernel
  · exact Lifetimes.initial_live_le_peak _
  · exact Lifetimes.initial_live_le_peak _
  · decide +kernel
  · decide +kernel
  · rw [local_peaks.1, local_peaks.2]
  · decide +kernel

theorem every_prefix {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front globalInitial = some middle) :
    middle.live.length ≤ 4 ∧ (middle.live.map Lifetimes.Lease.key).Nodup := by
  obtain ⟨result, whole, _, bound⟩ := composed_run
  have allRun : Lifetimes.run timing program.env (front ++ rest) globalInitial = some result := by
    rw [← split]; exact whole
  exact ⟨(Lifetimes.prefix_live_le_final_peak (Lifetimes.initial_live_le_peak _) ran allRun).trans
    bound, Lifetimes.run_unique (by decide +kernel) ran⟩

def groups := [c0.services.group, c1.services.group]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load groups axis time ≤ MachineContract.capacity supply axis := by
  have r0 : c0.services.group.reservation = ⟨0, 1100, ⟨1, 0, 0, 0, 0, 2⟩⟩ := by decide +kernel
  have r1 : c1.services.group.reservation = ⟨500, 1600, ⟨1, 0, 0, 0, 0, 2⟩⟩ := by decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [GadgetServices.load, groups, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, r0, r1, machine]
  cases axis <;> simp [GadgetServices.Reservation.load, GadgetServices.Profile.capacity,
    MachineContract.capacity] <;> split_ifs <;> omega

theorem composed_machine_admission :
    ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
      MachineContract.check timing program.env supply result.peak ops
        (VerifiedResources.factoryDemand factories) = true := by
  obtain ⟨result, ran, _, bound⟩ := composed_run
  refine ⟨result, ran, ?_⟩
  have accounting : groups.flatMap GadgetServices.CertifiedGroup.ops = c0.ops ++ c1.ops := by
    decide +kernel
  have accounted : ops.Perm (groups.flatMap GadgetServices.CertifiedGroup.ops) := by
    rw [accounting]
    exact source_weave.perm.symm
  exact GadgetServices.machine_check_of_reservations groups accounted supply full_reservations_fit
    result.peak (bound.trans (by decide +kernel : 4 ≤ supply.qubits)) (by decide +kernel)

#verify_clean hand_observation
#verify_clean local_runs
#verify_clean local_peaks
#verify_clean declared_local_budgets
#verify_clean disjoint_footprints
#verify_clean source_weave
#verify_clean composed_run
#verify_clean every_prefix
#verify_clean full_reservations_fit
#verify_clean composed_machine_admission
end private_staggered

namespace factory_parallel
sys_certify_scheduled_resources from
  "FormalRV/Examples/LifetimeInterleaving/factory_parallel.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 6 6000 := by
  decide +kernel

def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "makeState" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def c1 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "makeState" [.lit 3] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def leftInitial := Lifetimes.initial []
def rightInitial := Lifetimes.initial []
def globalInitial := Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))
def leftFoot : List Lifetimes.Key := [(.anc, 0), (.anc, 1), (.anc, 2)]
def rightFoot : List Lifetimes.Key := [(.anc, 3), (.anc, 4), (.anc, 5)]
def leftFinal := (Lifetimes.run timing program.env c0.ops leftInitial).get (by decide +kernel)
def rightFinal := (Lifetimes.run timing program.env c1.ops rightInitial).get (by decide +kernel)

theorem local_runs : Lifetimes.run timing program.env c0.ops leftInitial = some leftFinal ∧
    Lifetimes.run timing program.env c1.ops rightInitial = some rightFinal := by decide +kernel
theorem local_peaks : leftFinal.peak = 3 ∧ rightFinal.peak = 3 := by decide +kernel
theorem declared_local_budgets :
    AuthoredResourceSpec.readBudget specFields "makeState_" = some ⟨3, 6000⟩ ∧
    AuthoredResourceSpec.readBudget specFields "makeState_" = some ⟨3, 6000⟩ := by decide +kernel
theorem disjoint_footprints : List.Disjoint leftFoot rightFoot := by
  simp [leftFoot, rightFoot]

theorem source_weave : Weave c0.ops c1.ops ops := by
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  exact Weave.nil

theorem composed_run : ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
    result.live.Perm (leftFinal.live ++ rightFinal.live) ∧ result.peak ≤ 6 := by
  apply run_weave disjoint_footprints source_weave local_runs.1 local_runs.2
  · unfold covers; decide +kernel
  · unfold covers; decide +kernel
  · unfold within; decide +kernel
  · unfold within; decide +kernel
  · exact Lifetimes.initial_live_le_peak _
  · exact Lifetimes.initial_live_le_peak _
  · decide +kernel
  · decide +kernel
  · rw [local_peaks.1, local_peaks.2]
  · decide +kernel

theorem every_prefix {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front globalInitial = some middle) :
    middle.live.length ≤ 6 ∧ (middle.live.map Lifetimes.Lease.key).Nodup := by
  obtain ⟨result, whole, _, bound⟩ := composed_run
  have allRun : Lifetimes.run timing program.env (front ++ rest) globalInitial = some result := by
    rw [← split]; exact whole
  exact ⟨(Lifetimes.prefix_live_le_final_peak (Lifetimes.initial_live_le_peak _) ran allRun).trans
    bound, Lifetimes.run_unique (by decide +kernel) ran⟩

def groups := [c0.services.group, c1.services.group]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load groups axis time ≤ MachineContract.capacity supply axis := by
  have r0 : c0.services.group.reservation = ⟨0, 6000, ⟨1, 1, 1, 1, 1, 1⟩⟩ := by decide +kernel
  have r1 : c1.services.group.reservation = ⟨0, 6000, ⟨1, 1, 1, 1, 1, 1⟩⟩ := by decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [GadgetServices.load, groups, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, r0, r1, machine]
  cases axis <;> simp [GadgetServices.Reservation.load, GadgetServices.Profile.capacity,
    MachineContract.capacity] <;> split_ifs <;> omega

theorem composed_machine_admission :
    ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
      MachineContract.check timing program.env supply result.peak ops
        (VerifiedResources.factoryDemand factories) = true := by
  obtain ⟨result, ran, _, bound⟩ := composed_run
  refine ⟨result, ran, ?_⟩
  have accounting : groups.flatMap GadgetServices.CertifiedGroup.ops = c0.ops ++ c1.ops := by
    decide +kernel
  have accounted : ops.Perm (groups.flatMap GadgetServices.CertifiedGroup.ops) := by
    rw [accounting]
    exact source_weave.perm.symm
  exact GadgetServices.machine_check_of_reservations groups accounted supply full_reservations_fit
    result.peak (bound.trans (by decide +kernel : 6 ≤ supply.qubits)) (by decide +kernel)

#verify_clean hand_observation
#verify_clean local_runs
#verify_clean local_peaks
#verify_clean declared_local_budgets
#verify_clean disjoint_footprints
#verify_clean source_weave
#verify_clean composed_run
#verify_clean every_prefix
#verify_clean full_reservations_fit
#verify_clean composed_machine_admission
end factory_parallel

namespace factory_private
sys_certify_scheduled_resources from
  "FormalRV/Examples/LifetimeInterleaving/factory_private.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 6000 := by
  decide +kernel

def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "makeState" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def c1 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 3] ⟨.lit 1500, .ns⟩).get (by decide +kernel)
def leftInitial := Lifetimes.initial []
def rightInitial := Lifetimes.initial []
def globalInitial := Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))
def leftFoot : List Lifetimes.Key := [(.anc, 0), (.anc, 1), (.anc, 2)]
def rightFoot : List Lifetimes.Key := [(.anc, 3), (.anc, 4)]
def leftFinal := (Lifetimes.run timing program.env c0.ops leftInitial).get (by decide +kernel)
def rightFinal := (Lifetimes.run timing program.env c1.ops rightInitial).get (by decide +kernel)

theorem local_runs : Lifetimes.run timing program.env c0.ops leftInitial = some leftFinal ∧
    Lifetimes.run timing program.env c1.ops rightInitial = some rightFinal := by decide +kernel
theorem local_peaks : leftFinal.peak = 3 ∧ rightFinal.peak = 2 := by decide +kernel
theorem declared_local_budgets :
    AuthoredResourceSpec.readBudget specFields "makeState_" = some ⟨3, 6000⟩ ∧
    AuthoredResourceSpec.readBudget specFields "preparePair_" = some ⟨2, 1100⟩ := by decide +kernel
theorem disjoint_footprints : List.Disjoint leftFoot rightFoot := by
  simp [leftFoot, rightFoot]

theorem source_weave : Weave c0.ops c1.ops ops := by
  refine Weave.left _ ?_
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  refine Weave.right _ ?_
  refine Weave.right _ ?_
  refine Weave.left _ ?_
  exact Weave.nil

theorem composed_run : ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
    result.live.Perm (leftFinal.live ++ rightFinal.live) ∧ result.peak ≤ 5 := by
  apply run_weave disjoint_footprints source_weave local_runs.1 local_runs.2
  · unfold covers; decide +kernel
  · unfold covers; decide +kernel
  · unfold within; decide +kernel
  · unfold within; decide +kernel
  · exact Lifetimes.initial_live_le_peak _
  · exact Lifetimes.initial_live_le_peak _
  · decide +kernel
  · decide +kernel
  · rw [local_peaks.1, local_peaks.2]
  · decide +kernel

theorem every_prefix {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front globalInitial = some middle) :
    middle.live.length ≤ 5 ∧ (middle.live.map Lifetimes.Lease.key).Nodup := by
  obtain ⟨result, whole, _, bound⟩ := composed_run
  have allRun : Lifetimes.run timing program.env (front ++ rest) globalInitial = some result := by
    rw [← split]; exact whole
  exact ⟨(Lifetimes.prefix_live_le_final_peak (Lifetimes.initial_live_le_peak _) ran allRun).trans
    bound, Lifetimes.run_unique (by decide +kernel) ran⟩

def groups := [c0.services.group, c1.services.group]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load groups axis time ≤ MachineContract.capacity supply axis := by
  have r0 : c0.services.group.reservation = ⟨0, 6000, ⟨1, 1, 1, 1, 1, 1⟩⟩ := by decide +kernel
  have r1 : c1.services.group.reservation = ⟨1500, 2600, ⟨1, 0, 0, 0, 0, 2⟩⟩ := by decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [GadgetServices.load, groups, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, r0, r1, machine]
  cases axis <;> simp [GadgetServices.Reservation.load, GadgetServices.Profile.capacity,
    MachineContract.capacity] <;> split_ifs <;> omega

theorem composed_machine_admission :
    ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
      MachineContract.check timing program.env supply result.peak ops
        (VerifiedResources.factoryDemand factories) = true := by
  obtain ⟨result, ran, _, bound⟩ := composed_run
  refine ⟨result, ran, ?_⟩
  have accounting : groups.flatMap GadgetServices.CertifiedGroup.ops = c0.ops ++ c1.ops := by
    decide +kernel
  have accounted : ops.Perm (groups.flatMap GadgetServices.CertifiedGroup.ops) := by
    rw [accounting]
    exact source_weave.perm.symm
  exact GadgetServices.machine_check_of_reservations groups accounted supply full_reservations_fit
    result.peak (bound.trans (by decide +kernel : 5 ≤ supply.qubits)) (by decide +kernel)

#verify_clean hand_observation
#verify_clean local_runs
#verify_clean local_peaks
#verify_clean declared_local_budgets
#verify_clean disjoint_footprints
#verify_clean source_weave
#verify_clean composed_run
#verify_clean every_prefix
#verify_clean full_reservations_fit
#verify_clean composed_machine_admission
end factory_private

namespace borrowed_parallel
sys_certify_scheduled_resources from
  "FormalRV/Examples/LifetimeInterleaving/borrowed_parallel.sysprog"

theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 2 600 := by
  decide +kernel

def c0 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 1] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def c1 := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 0] ⟨.lit 500, .ns⟩).get (by decide +kernel)
def leftInitial := Lifetimes.initial [(.data, 1)]
def rightInitial := Lifetimes.initial [(.data, 0)]
def globalInitial := Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))
def leftFoot : List Lifetimes.Key := [(.data, 1)]
def rightFoot : List Lifetimes.Key := [(.data, 0)]
def leftFinal := (Lifetimes.run timing program.env c0.ops leftInitial).get (by decide +kernel)
def rightFinal := (Lifetimes.run timing program.env c1.ops rightInitial).get (by decide +kernel)

theorem local_runs : Lifetimes.run timing program.env c0.ops leftInitial = some leftFinal ∧
    Lifetimes.run timing program.env c1.ops rightInitial = some rightFinal := by decide +kernel
theorem local_peaks : leftFinal.peak = 1 ∧ rightFinal.peak = 1 := by decide +kernel
theorem declared_local_budgets :
    AuthoredResourceSpec.readBudget specFields "pulse_" = some ⟨1, 1000⟩ ∧
    AuthoredResourceSpec.readBudget specFields "pulse_" = some ⟨1, 1000⟩ := by decide +kernel
theorem disjoint_footprints : List.Disjoint leftFoot rightFoot := by
  simp [leftFoot, rightFoot]

theorem source_weave : Weave c0.ops c1.ops ops := by
  refine Weave.left _ ?_
  refine Weave.right _ ?_
  exact Weave.nil

theorem composed_run : ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
    result.live.Perm (leftFinal.live ++ rightFinal.live) ∧ result.peak ≤ 2 := by
  apply run_weave disjoint_footprints source_weave local_runs.1 local_runs.2
  · unfold covers; decide +kernel
  · unfold covers; decide +kernel
  · unfold within; decide +kernel
  · unfold within; decide +kernel
  · exact Lifetimes.initial_live_le_peak _
  · exact Lifetimes.initial_live_le_peak _
  · decide +kernel
  · decide +kernel
  · rw [local_peaks.1, local_peaks.2]
  · decide +kernel

theorem every_prefix {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front globalInitial = some middle) :
    middle.live.length ≤ 2 ∧ (middle.live.map Lifetimes.Lease.key).Nodup := by
  obtain ⟨result, whole, _, bound⟩ := composed_run
  have allRun : Lifetimes.run timing program.env (front ++ rest) globalInitial = some result := by
    rw [← split]; exact whole
  exact ⟨(Lifetimes.prefix_live_le_final_peak (Lifetimes.initial_live_le_peak _) ran allRun).trans
    bound, Lifetimes.run_unique (by decide +kernel) ran⟩

def groups := [c0.services.group, c1.services.group]
theorem full_reservations_fit (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load groups axis time ≤ MachineContract.capacity supply axis := by
  have r0 : c0.services.group.reservation = ⟨0, 1000, ⟨1, 0, 0, 0, 0, 0⟩⟩ := by decide +kernel
  have r1 : c1.services.group.reservation = ⟨500, 1500, ⟨1, 0, 0, 0, 0, 0⟩⟩ := by decide +kernel
  have machine : supply = ⟨8, 2, 2, 2, 32, 4, 10⟩ := by decide +kernel
  simp only [GadgetServices.load, groups, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, r0, r1, machine]
  cases axis <;> simp [GadgetServices.Reservation.load, GadgetServices.Profile.capacity,
    MachineContract.capacity] <;> split_ifs <;> omega

theorem composed_machine_admission :
    ∃ result, Lifetimes.run timing program.env ops globalInitial = some result ∧
      MachineContract.check timing program.env supply result.peak ops
        (VerifiedResources.factoryDemand factories) = true := by
  obtain ⟨result, ran, _, bound⟩ := composed_run
  refine ⟨result, ran, ?_⟩
  have accounting : groups.flatMap GadgetServices.CertifiedGroup.ops = c0.ops ++ c1.ops := by
    decide +kernel
  have accounted : ops.Perm (groups.flatMap GadgetServices.CertifiedGroup.ops) := by
    rw [accounting]
    exact source_weave.perm.symm
  exact GadgetServices.machine_check_of_reservations groups accounted supply full_reservations_fit
    result.peak (bound.trans (by decide +kernel : 2 ≤ supply.qubits)) (by decide +kernel)

#verify_clean hand_observation
#verify_clean local_runs
#verify_clean local_peaks
#verify_clean declared_local_budgets
#verify_clean disjoint_footprints
#verify_clean source_weave
#verify_clean composed_run
#verify_clean every_prefix
#verify_clean full_reservations_fit
#verify_clean composed_machine_admission
end borrowed_parallel

end FormalRV.Examples.LifetimeInterleaving
