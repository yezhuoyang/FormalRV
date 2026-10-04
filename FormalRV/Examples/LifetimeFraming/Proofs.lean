import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Services.CallServiceContract
import FormalRV.QParamSpecSys.Execution.LifetimeFraming

namespace FormalRV.Examples.LifetimeFraming
open QParamSpecSys FormalRV.System.SysProg
open QParamSpecSys.LifetimeFraming
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def leases (items : List (Lifetimes.Key × Nat)) : List Lifetimes.Lease :=
  items.map (fun pair ↦ ⟨pair.1, pair.2⟩)

namespace data_frame
sys_certify_scheduled_resources from "FormalRV/Examples/LifetimeFraming/data_frame.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 3 100 := by
  decide +kernel

def call := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "pulse" [.lit 2] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def foreign := leases [((.data, 0), 0), ((.data, 1), 0)]
def beforeLocal : Lifetimes.Ledger := ⟨leases [((.data, 2), 0)], 1, 0⟩
def afterLocal := (Lifetimes.run timing program.env call.ops beforeLocal).get (by decide +kernel)
def entry := (Lifetimes.run timing program.env (ops.take 0)
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)
def target := remembering 0 (framed foreign afterLocal)

theorem local_run : Lifetimes.run timing program.env call.ops beforeLocal = some afterLocal := by
  decide +kernel
theorem local_peak : afterLocal.peak = 1 := by decide +kernel
theorem entry_exact : entry = remembering 0 (framed foreign beforeLocal) := by
  decide +kernel
theorem caller_disjoint : apart program.env foreign call.ops := by
  unfold apart
  decide +kernel

theorem framed_run : Lifetimes.run timing program.env call.ops entry = some target := by
  rw [entry_exact]
  exact run_framed_with_history local_run caller_disjoint 0

theorem caller_prefix : Lifetimes.run timing program.env (ops.take (0 + call.ops.length))
    (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
      some target := by
  have accounted : ops.take (0 + call.ops.length) = ops.take 0 ++ call.ops := by
    decide +kernel
  have prefix_run : Lifetimes.run timing program.env (ops.take 0)
      (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
        some entry := by decide +kernel
  rw [accounted, Lifetimes.run_append, prefix_run, Option.bind_some]
  exact framed_run

theorem foreign_preserved : target.live = foreign ++ afterLocal.live := rfl
theorem framed_peak : target.peak = 3 := by decide +kernel
theorem all_prefix_capacity {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : call.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front entry = some middle) :
    middle.live.length ≤ 3 := by
  have accepted : Lifetimes.run timing program.env (front ++ rest) beforeLocal =
      some afterLocal := by rw [← split]; exact local_run
  have disjoint : apart program.env foreign (front ++ rest) := by
    rw [← split]; exact caller_disjoint
  rw [entry_exact] at ran
  have bound := prefix_capacity_with_history accepted disjoint
    (by decide +kernel : beforeLocal.live.length ≤ beforeLocal.peak) local_peak.le 0 ran
  have arithmetic : max 0 (foreign.length + 1) = 3 := by decide +kernel
  simpa only [arithmetic] using bound

#verify_clean hand_observation
#verify_clean local_run
#verify_clean local_peak
#verify_clean caller_disjoint
#verify_clean framed_run
#verify_clean caller_prefix
#verify_clean foreign_preserved
#verify_clean framed_peak
#verify_clean all_prefix_capacity
end data_frame

namespace private_frame
sys_certify_scheduled_resources from "FormalRV/Examples/LifetimeFraming/private_frame.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 1200 := by
  decide +kernel

def call := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def foreign := leases [((.data, 0), 0), ((.data, 1), 0), ((.data, 2), 0)]
def beforeLocal : Lifetimes.Ledger := ⟨leases [], 0, 0⟩
def afterLocal := (Lifetimes.run timing program.env call.ops beforeLocal).get (by decide +kernel)
def entry := (Lifetimes.run timing program.env (ops.take 0)
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)
def target := remembering 0 (framed foreign afterLocal)

theorem local_run : Lifetimes.run timing program.env call.ops beforeLocal = some afterLocal := by
  decide +kernel
theorem local_peak : afterLocal.peak = 2 := by decide +kernel
theorem entry_exact : entry = remembering 0 (framed foreign beforeLocal) := by
  decide +kernel
theorem caller_disjoint : apart program.env foreign call.ops := by
  unfold apart
  decide +kernel

theorem framed_run : Lifetimes.run timing program.env call.ops entry = some target := by
  rw [entry_exact]
  exact run_framed_with_history local_run caller_disjoint 0

theorem caller_prefix : Lifetimes.run timing program.env (ops.take (0 + call.ops.length))
    (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
      some target := by
  have accounted : ops.take (0 + call.ops.length) = ops.take 0 ++ call.ops := by
    decide +kernel
  have prefix_run : Lifetimes.run timing program.env (ops.take 0)
      (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
        some entry := by decide +kernel
  rw [accounted, Lifetimes.run_append, prefix_run, Option.bind_some]
  exact framed_run

theorem foreign_preserved : target.live = foreign ++ afterLocal.live := rfl
theorem framed_peak : target.peak = 5 := by decide +kernel
theorem all_prefix_capacity {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : call.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front entry = some middle) :
    middle.live.length ≤ 5 := by
  have accepted : Lifetimes.run timing program.env (front ++ rest) beforeLocal =
      some afterLocal := by rw [← split]; exact local_run
  have disjoint : apart program.env foreign (front ++ rest) := by
    rw [← split]; exact caller_disjoint
  rw [entry_exact] at ran
  have bound := prefix_capacity_with_history accepted disjoint
    (by decide +kernel : beforeLocal.live.length ≤ beforeLocal.peak) local_peak.le 0 ran
  have arithmetic : max 0 (foreign.length + 2) = 5 := by decide +kernel
  simpa only [arithmetic] using bound

#verify_clean hand_observation
#verify_clean local_run
#verify_clean local_peak
#verify_clean caller_disjoint
#verify_clean framed_run
#verify_clean caller_prefix
#verify_clean foreign_preserved
#verify_clean framed_peak
#verify_clean all_prefix_capacity
end private_frame

namespace factory_frame
sys_certify_scheduled_resources from "FormalRV/Examples/LifetimeFraming/factory_frame.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 6000 := by
  decide +kernel

def call := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "makeState" [.lit 0] ⟨.lit 0, .ns⟩).get (by decide +kernel)
def foreign := leases [((.data, 0), 0), ((.data, 1), 0)]
def beforeLocal : Lifetimes.Ledger := ⟨leases [], 0, 0⟩
def afterLocal := (Lifetimes.run timing program.env call.ops beforeLocal).get (by decide +kernel)
def entry := (Lifetimes.run timing program.env (ops.take 0)
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)
def target := remembering 0 (framed foreign afterLocal)

theorem local_run : Lifetimes.run timing program.env call.ops beforeLocal = some afterLocal := by
  decide +kernel
theorem local_peak : afterLocal.peak = 3 := by decide +kernel
theorem entry_exact : entry = remembering 0 (framed foreign beforeLocal) := by
  decide +kernel
theorem caller_disjoint : apart program.env foreign call.ops := by
  unfold apart
  decide +kernel

theorem framed_run : Lifetimes.run timing program.env call.ops entry = some target := by
  rw [entry_exact]
  exact run_framed_with_history local_run caller_disjoint 0

theorem caller_prefix : Lifetimes.run timing program.env (ops.take (0 + call.ops.length))
    (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
      some target := by
  have accounted : ops.take (0 + call.ops.length) = ops.take 0 ++ call.ops := by
    decide +kernel
  have prefix_run : Lifetimes.run timing program.env (ops.take 0)
      (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
        some entry := by decide +kernel
  rw [accounted, Lifetimes.run_append, prefix_run, Option.bind_some]
  exact framed_run

theorem foreign_preserved : target.live = foreign ++ afterLocal.live := rfl
theorem framed_peak : target.peak = 5 := by decide +kernel
theorem all_prefix_capacity {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : call.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front entry = some middle) :
    middle.live.length ≤ 5 := by
  have accepted : Lifetimes.run timing program.env (front ++ rest) beforeLocal =
      some afterLocal := by rw [← split]; exact local_run
  have disjoint : apart program.env foreign (front ++ rest) := by
    rw [← split]; exact caller_disjoint
  rw [entry_exact] at ran
  have bound := prefix_capacity_with_history accepted disjoint
    (by decide +kernel : beforeLocal.live.length ≤ beforeLocal.peak) local_peak.le 0 ran
  have arithmetic : max 0 (foreign.length + 3) = 5 := by decide +kernel
  simpa only [arithmetic] using bound

#verify_clean hand_observation
#verify_clean local_run
#verify_clean local_peak
#verify_clean caller_disjoint
#verify_clean framed_run
#verify_clean caller_prefix
#verify_clean foreign_preserved
#verify_clean framed_peak
#verify_clean all_prefix_capacity
end factory_frame

namespace retained_frame
sys_certify_scheduled_resources from "FormalRV/Examples/LifetimeFraming/retained_frame.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 4 2100 := by
  decide +kernel

def call := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 2] ⟨.lit 1000, .ns⟩).get (by decide +kernel)
def foreign := leases [((.anc, 0), 1000), ((.anc, 1), 1000)]
def beforeLocal : Lifetimes.Ledger := ⟨leases [], 0, 0⟩
def afterLocal := (Lifetimes.run timing program.env call.ops beforeLocal).get (by decide +kernel)
def entry := (Lifetimes.run timing program.env (ops.take 1)
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)
def target := remembering 2 (framed foreign afterLocal)

theorem local_run : Lifetimes.run timing program.env call.ops beforeLocal = some afterLocal := by
  decide +kernel
theorem local_peak : afterLocal.peak = 2 := by decide +kernel
theorem entry_exact : entry = remembering 2 (framed foreign beforeLocal) := by
  decide +kernel
theorem caller_disjoint : apart program.env foreign call.ops := by
  unfold apart
  decide +kernel

theorem framed_run : Lifetimes.run timing program.env call.ops entry = some target := by
  rw [entry_exact]
  exact run_framed_with_history local_run caller_disjoint 2

theorem caller_prefix : Lifetimes.run timing program.env (ops.take (1 + call.ops.length))
    (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
      some target := by
  have accounted : ops.take (1 + call.ops.length) = ops.take 1 ++ call.ops := by
    decide +kernel
  have prefix_run : Lifetimes.run timing program.env (ops.take 1)
      (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
        some entry := by decide +kernel
  rw [accounted, Lifetimes.run_append, prefix_run, Option.bind_some]
  exact framed_run

theorem foreign_preserved : target.live = foreign ++ afterLocal.live := rfl
theorem framed_peak : target.peak = 4 := by decide +kernel
theorem all_prefix_capacity {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : call.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front entry = some middle) :
    middle.live.length ≤ 4 := by
  have accepted : Lifetimes.run timing program.env (front ++ rest) beforeLocal =
      some afterLocal := by rw [← split]; exact local_run
  have disjoint : apart program.env foreign (front ++ rest) := by
    rw [← split]; exact caller_disjoint
  rw [entry_exact] at ran
  have bound := prefix_capacity_with_history accepted disjoint
    (by decide +kernel : beforeLocal.live.length ≤ beforeLocal.peak) local_peak.le 2 ran
  have arithmetic : max 2 (foreign.length + 2) = 4 := by decide +kernel
  simpa only [arithmetic] using bound

#verify_clean hand_observation
#verify_clean local_run
#verify_clean local_peak
#verify_clean caller_disjoint
#verify_clean framed_run
#verify_clean caller_prefix
#verify_clean foreign_preserved
#verify_clean framed_peak
#verify_clean all_prefix_capacity

def badCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 0] ⟨.lit 1000, .ns⟩).get (by decide +kernel)
theorem alias_locally_valid :
    (Lifetimes.run timing program.env badCall.ops beforeLocal).isSome = true := by decide +kernel
theorem alias_not_disjoint : ¬apart program.env foreign badCall.ops := by
  unfold apart
  decide +kernel
theorem alias_globally_refused : Lifetimes.run timing program.env badCall.ops entry = none := by
  decide +kernel
#verify_clean alias_locally_valid
#verify_clean alias_not_disjoint
#verify_clean alias_globally_refused
end retained_frame

namespace history_frame
sys_certify_scheduled_resources from "FormalRV/Examples/LifetimeFraming/history_frame.sysprog"
theorem hand_observation : TextResourceAudit.ScheduledMatches certificate 5 2100 := by
  decide +kernel

def call := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePair" [.lit 0] ⟨.lit 1000, .ns⟩).get (by decide +kernel)
def foreign := leases []
def beforeLocal : Lifetimes.Ledger := ⟨leases [], 0, 1000⟩
def afterLocal := (Lifetimes.run timing program.env call.ops beforeLocal).get (by decide +kernel)
def entry := (Lifetimes.run timing program.env (ops.take 2)
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))).get
    (by decide +kernel)
def target := remembering 5 (framed foreign afterLocal)

theorem local_run : Lifetimes.run timing program.env call.ops beforeLocal = some afterLocal := by
  decide +kernel
theorem local_peak : afterLocal.peak = 2 := by decide +kernel
theorem entry_exact : entry = remembering 5 (framed foreign beforeLocal) := by
  decide +kernel
theorem caller_disjoint : apart program.env foreign call.ops := by
  unfold apart
  decide +kernel

theorem framed_run : Lifetimes.run timing program.env call.ops entry = some target := by
  rw [entry_exact]
  exact run_framed_with_history local_run caller_disjoint 5

theorem caller_prefix : Lifetimes.run timing program.env (ops.take (2 + call.ops.length))
    (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
      some target := by
  have accounted : ops.take (2 + call.ops.length) = ops.take 2 ++ call.ops := by
    decide +kernel
  have prefix_run : Lifetimes.run timing program.env (ops.take 2)
      (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env))) =
        some entry := by decide +kernel
  rw [accounted, Lifetimes.run_append, prefix_run, Option.bind_some]
  exact framed_run

theorem foreign_preserved : target.live = foreign ++ afterLocal.live := rfl
theorem framed_peak : target.peak = 5 := by decide +kernel
theorem all_prefix_capacity {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (split : call.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front entry = some middle) :
    middle.live.length ≤ 5 := by
  have accepted : Lifetimes.run timing program.env (front ++ rest) beforeLocal =
      some afterLocal := by rw [← split]; exact local_run
  have disjoint : apart program.env foreign (front ++ rest) := by
    rw [← split]; exact caller_disjoint
  rw [entry_exact] at ran
  have bound := prefix_capacity_with_history accepted disjoint
    (by decide +kernel : beforeLocal.live.length ≤ beforeLocal.peak) local_peak.le 5 ran
  have arithmetic : max 5 (foreign.length + 2) = 5 := by decide +kernel
  simpa only [arithmetic] using bound

#verify_clean hand_observation
#verify_clean local_run
#verify_clean local_peak
#verify_clean caller_disjoint
#verify_clean framed_run
#verify_clean caller_prefix
#verify_clean foreign_preserved
#verify_clean framed_peak
#verify_clean all_prefix_capacity
end history_frame

end FormalRV.Examples.LifetimeFraming
