import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings

/-!
Bindings for the exact requested draft, independent of its semantic proof modules.
The existing namespace is retained so downstream theorem statements stay compatible.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTRead

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs geGadgets)

prog_env draftGadgets from "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"
qparmspec_def draftRead from "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"
  for "gIdealIQFTRead"
theorem draft_gadgets : draftGadgets = geGadgets := rfl

#verify_clean draft_gadgets

end FormalRV.Audit.GidneyEkera2021.HoareIQFTRead

namespace FormalRV.Audit.GidneyEkera2021.HoareProgram

open FormalRV.Shor.Program.GateLang

prog_def draftProgram from "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"


end FormalRV.Audit.GidneyEkera2021.HoareProgram

namespace FormalRV.Audit.GidneyEkera2021.HoareGeometry

open FormalRV.QParamSpec.QParamSpec

qparmspec_def draftTop from "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"
  for "ge2021Ideal"


end FormalRV.Audit.GidneyEkera2021.HoareGeometry
