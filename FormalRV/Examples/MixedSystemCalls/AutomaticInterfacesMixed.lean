import FormalRV.Examples.MixedSystemCalls.AutomaticComposition
import FormalRV.QParamSpecSys.CallExecution.AutomaticSourceExecution

/-! Exercise inferred interfaces on existing mixed caller/gadget/loop traces with routes,
decoders, magic factories, private ancillas and explicit releases. The previous global interpreter
certificates are not inputs: the new region comes only from admitted source events and local rules.
-/
namespace FormalRV.Examples.MixedSystemCalls.AutomaticInterfacesMixed
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

namespace Two
open AutomaticComposition.Two
def inferred := (SourceProtocolInterfaces.assemble events (Protocol.initial [])).get
  (by decide +kernel)

theorem resources : ∃ result : VerifiedResources.Certificate timing program.env supply factories 2
    (Materialize.asProgram scheduled), result.ledger.peak ≤ 6 :=
  AutomaticSourceExecution.verified source_services physicalPlan inferred
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#verify_clean inferred
#verify_clean resources
end Two

namespace Three
open AutomaticComposition.Three
def inferred := (SourceProtocolInterfaces.assemble events (Protocol.initial [])).get
  (by decide +kernel)

theorem resources : ∃ result : VerifiedResources.Certificate timing program.env supply factories 2
    (Materialize.asProgram scheduled), result.ledger.peak ≤ 6 :=
  AutomaticSourceExecution.verified source_services physicalPlan inferred
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#verify_clean inferred
#verify_clean resources
end Three
end FormalRV.Examples.MixedSystemCalls.AutomaticInterfacesMixed
