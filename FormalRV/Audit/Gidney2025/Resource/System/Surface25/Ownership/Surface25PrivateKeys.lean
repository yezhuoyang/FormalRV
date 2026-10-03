import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25BorrowedData
import FormalRV.QParamSpecSys.BorrowedInputParts

/-! Cache only the private identity projection. This data module imports compact footprints,
not runtime local-contract constructors, so reflection cannot initialize those constructors. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25PrivateKeys
open FormalRV.QParamSpecSys Surface25Completion Surface25LocalMemory
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

sys_keys keys := (Surface25BorrowedData.footprints.flatMap
  BorrowedInputAssembly.Footprint.opened).eraseDups

theorem inferred : keys = (Surface25BorrowedData.footprints.flatMap
    BorrowedInputAssembly.Footprint.opened).eraseDups := by dedup_keys_by_parts

theorem opened : (bodyOps.flatMap (LifetimeFrame.opened program.env)).eraseDups = keys := by
  have projected := congrArg (fun items : List BorrowedInputAssembly.Footprint ↦
    (items.flatMap BorrowedInputAssembly.Footprint.opened).eraseDups)
      Surface25BorrowedData.footprints_exact
  have actual : (Surface25BorrowedData.footprints.flatMap
      BorrowedInputAssembly.Footprint.opened).eraseDups =
      (bodyOps.flatMap (LifetimeFrame.opened program.env)).eraseDups := by
    simpa only [List.flatMap_map, Function.comp_def, BorrowedInputAssembly.project] using projected
  exact actual.symm.trans inferred.symm

theorem count : keys.length = 624 := by rfl

#verify_clean inferred
#verify_clean opened
#verify_clean count
end FormalRV.Audit.SystemPaperInputs.Surface25PrivateKeys
