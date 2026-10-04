import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionAssembly
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Reuse the existing two-factory text control. A factory's workspace remains live through
production and is explicitly released together with its prepared output qubits.
-/
namespace FormalRV.Examples.ScalableLifetimeSelection.Factory
open FormalRV.System.SysProg FormalRV.QParamSpecSys Lifetimes LifetimeSelection
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
set_option Elab.async false
set_option sys.lifetimeSelection.blockSize 1

sys_certify_scheduled_resources from "FormalRV/Examples/MachineParameters/factory_slots.sysprog"

theorem observation : TextResourceAudit.ScheduledMatches certificate 6 6000 := by decide +kernel

theorem memory_selected : Derivation timing program.env ops (initial []) ledger := by
  lifetime_by_selection

theorem canonical : run timing program.env ops (initial []) = some ledger :=
  closed_run memory_selected (by decide +kernel)

theorem held_workspace : ∃ ready,
    run timing program.env (ops.take 3) (initial []) = some ready ∧
    ready.live.length = 6 ∧ ready.peak = 6 ∧
    ready.live.all (fun lease ↦ lease.busyUntil == 6000) = true := by
  refine ⟨⟨[⟨(.anc, 0), 6000⟩, ⟨(.anc, 1), 6000⟩, ⟨(.anc, 2), 6000⟩,
    ⟨(.anc, 3), 6000⟩, ⟨(.anc, 4), 6000⟩, ⟨(.anc, 5), 6000⟩], 6, 1000⟩, ?_⟩
  decide +kernel

theorem late_factory_refused :
    run { timing with magicLatencyNs := 5001 } program.env ops (initial []) = none :=
  by decide +kernel

example : True := by
  fail_if_success
    have : Derivation { timing with magicLatencyNs := 5001 } program.env ops
        (initial []) ledger := by lifetime_by_selection
  trivial

#verify_clean observation
#verify_clean memory_selected
#verify_clean canonical
#verify_clean held_workspace
#verify_clean late_factory_refused
end FormalRV.Examples.ScalableLifetimeSelection.Factory
