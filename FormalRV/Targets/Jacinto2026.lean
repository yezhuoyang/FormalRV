import FormalRV.Audit.Jacinto2026.Semantic.Bindings.Source
import FormalRV.Audit.Jacinto2026.Resource.Logical.PaperModel
import FormalRV.Audit.Jacinto2026.Semantic.Driver.Top
import FormalRV.Audit.Jacinto2026.Semantic.Validation.PaperPointRequires
import FormalRV.Audit.Jacinto2026.Semantic.Driver.AdderLower
import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Pair
import FormalRV.Audit.Jacinto2026.Semantic.Driver.LookupLower
import FormalRV.Audit.Semantic.Shared.Lookup.FlatQROM
import FormalRV.Audit.Semantic.Shared.Lookup.PhaseLeaf
import FormalRV.Audit.Semantic.Shared.Lookup.UnaryReg
import FormalRV.Audit.Semantic.Shared.Lookup.Unlookup
import FormalRV.Audit.Semantic.Shared.Lookup.LookupAdd
import FormalRV.Audit.Jacinto2026.Semantic.Driver.UnlookupLower
import FormalRV.Audit.Jacinto2026.Semantic.Driver.LookupAddLower
import FormalRV.Audit.Jacinto2026.Semantic.Driver.Window
import FormalRV.Audit.Jacinto2026.Semantic.Driver.PassLower
import FormalRV.Audit.Jacinto2026.Semantic.Driver.Pass
import FormalRV.Audit.Jacinto2026.Semantic.Driver.MulValue
import FormalRV.Audit.Jacinto2026.Semantic.Driver.MulContract
import FormalRV.Audit.Semantic.Shared.Arithmetic.ConstCarry.CtrlAdd

/-!
# Build target `FormalRV.Targets.Jacinto2026`

The Jacinto, Gouzien and Sangouard 2026 logical program (Gouzien–Sangouard windowed modular
exponentiation at `w_e = w_m = 5`, `c_pad = 28`): the parsed source and its reuse of the measured
Gidney adder and GE2021's `hadamards`, the exact arithmetic of the paper's space formulas and
idle-error term, and the source row `jacinto2026` from the named contracts of its coset
initialiser and windowed multiplication (`Semantic/Driver/Top.jc_top_semantic`: the readout
recovers the order with probability at least `1 − ehTail − 2^−ehB`), instantiated at the monolithic
point, where the `requires` holds and the bound is at least 0.87 (`Semantic/Validation`). The
windowed multiplication's contract is proved (`Driver/MulContract.jc_mult_contract`: lookup, measured
adder and measured unlookup composed on label pairs, `Shared/Lookup/LookupAdd`), so the row holds
from the coset initialiser's contract alone (`Driver/Top.jc_top_semantic_of_cosets`); that
contract is a premise, not yet proved, and the `.prog` → `.qppm` step is not covered. This target does not certify the
paper's distributed execution (Bell pairs, seam surgery, per-link rates), its factories or
physical resources.

Build with `lake build FormalRV.Targets.Jacinto2026`. After external source edits, use the
repository's source-aware build helper to avoid stale parser bindings.
-/
