import FormalRV.Audit.Jacinto2026.Semantic.Bindings.Source
import FormalRV.Audit.Jacinto2026.Resource.Logical.PaperModel

/-!
# Build target `FormalRV.Targets.Jacinto2026`

The Jacinto, Gouzien and Sangouard 2026 logical program (Gouzien–Sangouard windowed modular
exponentiation at `w_e = w_m = 5`, `c_pad = 28`): the parsed source and its reuse of the measured
Gidney adder and GE2021's `hadamards`, and the exact arithmetic of the paper's space formulas and
idle-error term. This target does not certify the paper's distributed execution (Bell pairs, seam
surgery, per-link rates), its factories or physical resources, and it does not prove factoring
success.

Build with `lake build FormalRV.Targets.Jacinto2026`. After external source edits, use the
repository's source-aware build helper to avoid stale parser bindings.
-/
