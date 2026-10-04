import FormalRV.Compile.System.Protocol.SystemWrapperScope
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Actual nested positive-maintenance output. The opaque factory-free resource
certificates and local wrapper scope facts share the same parsed SysProg. -/
namespace FormalRV.Examples.IdleScope.Data
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrument FormalRV.QParamPPM.Instrument
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from
  "FormalRV/Examples/IdleScope/data_rv_maint_data_present.sysprog"

def wrapper : SysProg := match program.body with
  | .forRange _ _ _ _ body => body
  | _ => .skip
def body : SysProg := match wrapper with | .forRange _ _ _ _ body => body | _ => .skip
def enabled : FormalRV.QEC.Parametric.IdxExpr := match wrapper with
  | .forRange _ _ hi _ _ => hi
  | _ => .lit 0
def period : Time := match wrapper with
  | .forRange _ _ _ period _ => period
  | _ => ⟨.lit 0, .ns⟩

theorem actual_shape :
    wrapper = .forRange "rv_maint_data_present_1" (.lit 0) enabled period body := rfl

theorem actual_fresh : SystemWrapperScope.bodyFree "rv_maint_data_present_1" body = true :=
  by decide +kernel

theorem every_operation_unchanged (op : SysOp) (member : op ∈ SystemWrapperScope.leaves body)
    (bindings : Materialize.Bindings) (value offset : Nat) :
    Materialize.instantiateOp (("rv_maint_data_present_1", value) :: bindings) offset op =
      Materialize.instantiateOp bindings offset op :=
  SystemWrapperScope.body_instantiated _ _ actual_fresh op member value offset bindings

theorem actual_execution {α : Type*} (leaf : Leaf α) (calls : Calls α)
    (env : Environment) (offset : Nat) (state : State α) :
    run leaf calls env offset wrapper state =
      if enabled.eval env = 0 then .ok [state]
      else run leaf calls (SystemInstrument.bind env "rv_maint_data_present_1" 0)
        offset body state := by
  rw [actual_shape]
  apply SystemWrapperScope.binary_execution
  change 1 - _ ≤ 1
  omega

theorem hand_resources : TextResourceAudit.ScheduledMatches certificate 9 9700 := by decide +kernel

#verify_clean actual_shape
#verify_clean actual_fresh
#verify_clean every_operation_unchanged
#verify_clean actual_execution
#verify_clean hand_resources
end FormalRV.Examples.IdleScope.Data

namespace FormalRV.Examples.IdleScope.Family
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from
  "FormalRV/Examples/IdleScope/family_rv_maint_family_present.sysprog"
theorem hand_resources : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 10 23400 := by decide +kernel
#verify_clean hand_resources
end FormalRV.Examples.IdleScope.Family

namespace FormalRV.Examples.IdleScope.Block
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
sys_certify_scheduled_resources from "FormalRV/Examples/IdleScope/block_rv_maint_present.sysprog"
theorem hand_resources : FormalRV.QParamSpecSys.TextResourceAudit.ScheduledMatches
    certificate 6 10700 := by decide +kernel
#verify_clean hand_resources
end FormalRV.Examples.IdleScope.Block
