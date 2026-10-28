import FormalRV.QParamSpec.QParam.QParamFromProg
import FormalRV.Verifier.ProofGate

/-!
# The coherent lookup-add obligation is written by its source

These pins check the actual amplitude binders and both coherent state columns. The new source
definition specifies independent modular additions into packed accumulator pieces, with the
table bits grouped by `gSep`. They establish the content of the obligation, not its correctness.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareLookupAddContract

open FormalRV.QParamSpec.QParamSpec

qparmspec_defs definitions from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"


end FormalRV.Audit.GidneyEkera2021.HoareLookupAddContract
