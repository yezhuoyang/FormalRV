/-
  scripts/ge_probe_topres.lean — ⚠ PROBE.  The PARSE of `spec ge2021Ideal`'s `resource` block, so
  §24's `*_resource_is_the_parse` pin is read off the artifact rather than transcribed by eye.
-/
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.QParamBinding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4000000

namespace GeProbeTopRes

open FormalRV.QParamSpec.QParamSpec

qparmspec_def R from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "ge2021Ideal"

#eval R.resource.map (fun p => (reprStr p.1, reprStr p.2))

end GeProbeTopRes
