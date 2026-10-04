import FormalRV.Examples.GE2021Round.TraceData
import FormalRV.QParamSpecSys.Materialize.ChronologicalIdentity
import FormalRV.QParamSpecSys.Materialize.LinearMaterialize

/-! The compiler already emitted chronological starts, including concurrent equal-time
instructions. Reuse their original occurrence IDs. Checking adjacent times proves the same
indexed-schedule witness without a quadratic permutation or pairwise decision procedure. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem adjacent : (raw.map (fun op ↦ op.startAt.toNs program.env)).IsChain (· ≤ ·) := by
  decide +kernel

def schedule := ChronologicalIdentity.witness program.env raw adjacent
def ordering := List.range raw.length

theorem selected : ops = IndexedSchedule.select raw schedule.order :=
  (ChronologicalIdentity.selected program.env raw adjacent).symm

theorem materialized :
    Materialize.materialize traversal_fuel program.witness program.gadgets program.body = some raw := by
  rw [← LinearMaterialize.materialize_eq]
  rfl

#verify_clean adjacent
#verify_clean materialized
#verify_clean selected
#verify_clean schedule

end FormalRV.Examples.GE2021Round.Resource
