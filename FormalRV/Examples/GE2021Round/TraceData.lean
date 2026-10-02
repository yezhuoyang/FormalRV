import FormalRV.Examples.GE2021Round.Input

/-! Cached candidate data for the fixed extraction. These declarations prove no resource or
source claim. Trace checks source materialization and ordering; Lifetimes checks the ledger.
Keeping the candidates separate avoids regenerating them whenever a proof is refined. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def totals := program.totals.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory specFields)

sys_trace raw := Materialize.materialize traversal_fuel program.witness program.gadgets program.body

def ops := raw

sys_ledger ledger := Lifetimes.run timing program.env ops
  (Lifetimes.initial (VerifiedResources.dataInputs (totals.data.eval program.env)))

end FormalRV.Examples.GE2021Round.Resource
