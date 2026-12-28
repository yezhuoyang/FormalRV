import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings

/-!
# Bindings for the readout-resource source of GE2021

This module binds the source
`FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog` independently of the
semantic proof modules: its gadget table `readoutGadgets`, its `gIdealIQFTRead` block `readoutRow`,
its program `readoutProgram` and its top block `readoutTopRow`. `readoutGadgets_eq` shows that its
gadget table is the program's, `geGadgets`. The namespaces `HoareIQFTRead`, `HoareProgram` and
`HoareGeometry` keep the downstream theorem statements' names.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTRead

open FormalRV.QParamSpec
open FormalRV.QParam.GateLang
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs geGadgets)

prog_env readoutGadgets from
  "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"
qparmspec_def readoutRow from
  "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"
  for "gIdealIQFTRead"
theorem readoutGadgets_eq : readoutGadgets = geGadgets := rfl

#verify_clean readoutGadgets_eq

end FormalRV.Audit.GidneyEkera2021.HoareIQFTRead

namespace FormalRV.Audit.GidneyEkera2021.HoareProgram

open FormalRV.QParam.GateLang

prog_def readoutProgram from
  "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"


end FormalRV.Audit.GidneyEkera2021.HoareProgram

namespace FormalRV.Audit.GidneyEkera2021.HoareGeometry

open FormalRV.QParamSpec

qparmspec_def readoutTopRow
    from "FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog"
  for "ge2021Ideal"


end FormalRV.Audit.GidneyEkera2021.HoareGeometry
