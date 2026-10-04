import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCompilation
import FormalRV.Examples.DJ.ScopedArtifact

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.DJ.ScopedCompilation

open FormalRV.QParamSpecPPM.ScopedCompilation
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.DJ.ScopedArtifact

prog_def source from "FormalRV/Examples/DJ/DJ.prog"
prog_env sourceGadgets from "FormalRV/Examples/DJ/DJ.prog"

theorem executable_pin :
    compiledExecutable sourceGadgets 1024 (.var "__AB") (.var "__MB") (.var "__M") source =
      executable body.file.gadgets 1024 (.var "__AB") (.var "__MB") (.var "__M") body.file.prog :=
  by decide

theorem executable_is_present :
    (executable body.file.gadgets 1024 (.var "__AB") (.var "__MB") (.var "__M")
      body.file.prog).isSome = true := by decide

#verify_clean executable_pin
#verify_clean executable_is_present

end FormalRV.Examples.DJ.ScopedCompilation
