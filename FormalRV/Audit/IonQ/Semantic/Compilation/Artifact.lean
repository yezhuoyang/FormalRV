import FormalRV.Audit.IonQ.Semantic.Compilation.Inlined
import FormalRV.Descent.Passes.Printed
import FormalRV.Descent.Passes.CczLeaf.ProgramPointwise
import FormalRV.QParamSpecPPM.Surface.FromQppmKernel

/-!
# The stored `IonQ.qppm`, bound for the kernel

`iqArtifact` is the parse of the stage [IonQ.qppm](../../IonQ.qppm/sources).  It is declared and not
compiled (`qppm_file_def_kernel`): the code generator does not walk a literal of 1.9 MB.  The
statements about it are decided by the kernel (`ArtifactPins`, `ArtifactIsTheCompilation`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

qppm_file_def_kernel iqArtifact from "FormalRV/Audit/IonQ/IonQ.qppm"

/-- The artifact has all 80 gadgets: the 71 of the paper's arithmetic and the nine cells of the
measured adder. -/
theorem artifact_gadget_count : iqArtifact.gadgets.length = 80 := by
  qppm_kernel_rfl

/-- The inlined source has as many. -/
theorem inlined_gadget_count : iqInlinedGadgets.length = 80 := by
  qppm_kernel_rfl

end FormalRV.Audit.IonQ.Compilation
