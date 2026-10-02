import FormalRV.Examples.GE2021Preparation.LocalChecks

/-! Exact source expansion of the complete preparation file. No resource limit is
admitted merely by materializing this trace. -/
namespace FormalRV.Examples.GE2021Preparation.Trace
open FormalRV.System.SysProg FormalRV.QParamSpecSys LinkedInput TraceData
set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 64000000
set_option Elab.async false
theorem source : Materialize.Expands program.gadgets program.witness [] [] 0 program.body ops :=
  PrimitiveSourceList.file_source program ops (by rfl) (by decide +kernel) LocalChecks.normalized

theorem count : ops.length = 166868 := by decide +kernel

#verify_clean source
#verify_clean count
end FormalRV.Examples.GE2021Preparation.Trace
