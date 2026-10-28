import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpecPPM.Surface.FromQppm

/-!
# Parsed Deutsch–Jozsa source and target artifacts

This module parses the DJ source `DJ.prog` into `djProgC` and the compiled target `DJ.qppm` into
`djQppm`, independent of any compiler-correctness claim. Keeping their original namespace
`ArtifactIsTheCompilation` preserves the constants used by gadget and specification proofs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.ArtifactIsTheCompilation

prog_def djProgC from "FormalRV/Examples/DJ/DJ.prog"

qppm_file_def djQppm from "FormalRV/Examples/DJ/DJ.qppm"

end FormalRV.Examples.DJ.ArtifactIsTheCompilation
