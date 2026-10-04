import FormalRV.QParamSpecSys.SSA.LifetimeRetirement
import FormalRV.Examples.SystemAudit.Proofs
import FormalRV.Examples.SplitBinding.split1000
import FormalRV.Examples.SplitBinding.split2000
import FormalRV.Examples.SplitBinding.split_serial_decoder

/-!
Retirement is derived for every release occurrence of real admitted traces, not established
by scanning a hand-selected suffix. Factory workspace and fresh-name physical pool reuse are
covered alongside the three optimized split schedules. The existing machine certificates and
SSA evidence are reused.
-/

namespace FormalRV.Examples.LifetimeRetirement

open FormalRV.System.SysProg FormalRV.QParamSpecSys

namespace Reuse
open SystemAudit.reuse

theorem every_release (position : Fin ops.length) (index : Nat)
    (returned : (.anc, index) ∈ Lifetimes.releasedKeys program.env (ops.get position)) :
    (∀ op ∈ ops.drop (position.val + 1),
      (.anc, index) ∉ LifetimeFrame.touched program.env op) ∧
      (.anc, index) ∉ PoolRealization.liveKeys ledger :=
  retired_ancilla_names position index returned

/-- Eight distinct SSA names require exactly four simultaneous physical slots. -/
theorem four_slots (capacity : Nat) :
    (∃ incoming : PoolRealization.Placement capacity (Lifetimes.initial []),
      ∃ outgoing : PoolRealization.Placement capacity ledger,
        PoolRealization.Realizes timing program.env capacity incoming ops outgoing) ↔
      4 ≤ capacity := by
  simpa using PoolRealization.certificate_pool_minimal region capacity

#verify_clean every_release
#verify_clean four_slots
end Reuse

namespace Factory
open SystemAudit.factory

theorem every_workspace_release (position : Fin ops.length) (index : Nat)
    (returned : (.anc, index) ∈ Lifetimes.releasedKeys program.env (ops.get position)) :
    (∀ op ∈ ops.drop (position.val + 1),
      (.anc, index) ∉ LifetimeFrame.touched program.env op) ∧
      (.anc, index) ∉ PoolRealization.liveKeys ledger :=
  retired_ancilla_names position index returned

theorem workspace_is_historical :
    (.anc, 1) ∈ WholeTraceSSA.allocations program.env ops ∧
      (.anc, 2) ∈ WholeTraceSSA.allocations program.env ops := by decide +kernel

#verify_clean every_workspace_release
#verify_clean workspace_is_historical
end Factory

namespace Fast
open SplitBinding.split1000

theorem scheduled_ssa : WholeTraceSSA.check program.env ops = true := executed_trace_ssa_checked

theorem every_release (position : Fin ops.length) (index : Nat)
    (returned : (.anc, index) ∈ Lifetimes.releasedKeys program.env (ops.get position)) :
    (∀ op ∈ ops.drop (position.val + 1),
      (.anc, index) ∉ LifetimeFrame.touched program.env op) ∧
      (.anc, index) ∉ PoolRealization.liveKeys ledger :=
  retired_ancilla_names position index returned

#verify_clean scheduled_ssa
#verify_clean every_release
end Fast

namespace Slow
open SplitBinding.split2000

theorem scheduled_ssa : WholeTraceSSA.check program.env ops = true := executed_trace_ssa_checked

theorem every_release (position : Fin ops.length) (index : Nat)
    (returned : (.anc, index) ∈ Lifetimes.releasedKeys program.env (ops.get position)) :
    (∀ op ∈ ops.drop (position.val + 1),
      (.anc, index) ∉ LifetimeFrame.touched program.env op) ∧
      (.anc, index) ∉ PoolRealization.liveKeys ledger :=
  retired_ancilla_names position index returned

#verify_clean scheduled_ssa
#verify_clean every_release
end Slow

namespace SerialDecoder
open SplitBinding.split_serial_decoder

theorem scheduled_ssa : WholeTraceSSA.check program.env ops = true := executed_trace_ssa_checked

theorem every_release (position : Fin ops.length) (index : Nat)
    (returned : (.anc, index) ∈ Lifetimes.releasedKeys program.env (ops.get position)) :
    (∀ op ∈ ops.drop (position.val + 1),
      (.anc, index) ∉ LifetimeFrame.touched program.env op) ∧
      (.anc, index) ∉ PoolRealization.liveKeys ledger :=
  retired_ancilla_names position index returned

#verify_clean scheduled_ssa
#verify_clean every_release
end SerialDecoder

end FormalRV.Examples.LifetimeRetirement
