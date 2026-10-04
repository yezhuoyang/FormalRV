import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm

/-!
The parsed DJ source and target, independent of any compiler-correctness claim. Keeping their
original namespace preserves the constants used by gadget and specification proofs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.ArtifactIsTheCompilation

prog_def djProgC from "FormalRV/Examples/DJ/DJ.prog"

qppm_file_def djQppm from "FormalRV/Examples/DJ/DJ.qppm"

end FormalRV.Examples.DJ.ArtifactIsTheCompilation
