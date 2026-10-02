import FormalRV.Examples.ScheduledExtraction.lp2_one

namespace FormalRV.Examples.ScheduledExtraction.OrderControls
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile.SystemExtraction
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_def mutant from "FormalRV/Examples/ScheduledExtraction/late_h.sysprog"
sys_trace raw := Materialize.materialize 4096 mutant.witness mutant.gadgets mutant.body

def round := raw.take 34

-- This is the limitation of inspecting the original list without connecting its schedule.
theorem syntax_alone_accepts : checkRound lp2.code mutant.env ⟨0,0,0⟩ round = true := by
  decide +kernel

theorem execution_order_refuses :
    FormalRV.Compile.ScheduledExtraction.check lp2.code mutant.env ⟨0,0,0⟩ round = false := by
  decide +kernel

-- The existing complete schedule certificate also refuses the dependency reversal.
sys_order ordering := ((List.finRange raw.length).mergeSort
  (fun i j ↦ decide ((raw.get i).startAt.toNs mutant.env < (raw.get j).startAt.toNs mutant.env ∨
    ((raw.get i).startAt.toNs mutant.env = (raw.get j).startAt.toNs mutant.env ∧
      i.val ≤ j.val)))).map Fin.val

def schedule := (IndexedSchedule.read mutant.env raw ordering).get (by decide +kernel)

theorem named_dependency_refuses :
    ScheduledResources.preservesNamedOrder mutant.env raw schedule = false := by decide +kernel

#verify_clean syntax_alone_accepts
#verify_clean execution_order_refuses
#verify_clean named_dependency_refuses
end FormalRV.Examples.ScheduledExtraction.OrderControls
