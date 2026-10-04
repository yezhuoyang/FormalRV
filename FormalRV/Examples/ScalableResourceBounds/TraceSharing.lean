import FormalRV.QParamSpecSys.Certificate.ResourceReflection

/-! Trace sharing preserves every occurrence and field, including unsorted timestamps.
These are data-exactness checks, not resource certificates for the generated instructions. -/
namespace FormalRV.Examples.ScalableResourceBounds.TraceSharing
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def operation (i : Nat) : SysOp :=
  { kind := .gate1q (i % 4)
    qubits := [Site.dataAt (.lit (i % 7))]
    startAt := ⟨.lit (500 - 3 * i), .ns⟩
    adaptive := i % 2 == 0 }

def expected : List SysOp := (List.range 130).map operation
sys_trace shared := some expected
sys_trace short := some (expected.take 64)
sys_trace empty := some ([] : List SysOp)

theorem long_exact : shared = expected := by rfl
theorem short_exact : short = expected.take 64 := by rfl
theorem empty_exact : empty = [] := by rfl

#verify_clean long_exact
#verify_clean short_exact
#verify_clean empty_exact
end FormalRV.Examples.ScalableResourceBounds.TraceSharing
