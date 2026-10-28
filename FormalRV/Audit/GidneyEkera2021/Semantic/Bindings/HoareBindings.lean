import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings

/-!
# Bindings for the readout-resource draft of GE2021

This module binds the draft source `FormalRV/Audit/GidneyEkera2021/Semantic/Inputs/GE2021.readout_resource.prog` independently of the
semantic proof modules: its gadget table `draftGadgets`, its `gIdealIQFTRead` block `draftRead`, its
program `draftProgram` and its top block `draftTop`. `draft_gadgets` shows that the draft's gadget table
is the production `geGadgets`. The namespaces `HoareIQFTRead`, `HoareProgram` and `HoareGeometry` keep
the downstream theorem statements' names.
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
