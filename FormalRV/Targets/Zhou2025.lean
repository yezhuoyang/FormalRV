import FormalRV.Audit.Zhou2025.Semantic.Bindings.Source
import FormalRV.Audit.Zhou2025.Resource.Logical.PaperModel
import FormalRV.Audit.Zhou2025.Resource.Logical.ToffoliCount

/-!
# Build target `FormalRV.Targets.Zhou2025`

The Zhou et al. 2025 logical program (GE2021 arithmetic at Table II's parameters, iterative phase
estimation): the parsed source and its reuse of GE2021's gadgets, the Toffoli count of the parsed
source at the paper point, and the paper-model certificate. This target does not certify the
paper's transversal-gate execution, atom movement, decoding, factories or physical resources, and
it does not prove factoring success.

Build with `lake build FormalRV.Targets.Zhou2025`. After external source edits, use the
repository's source-aware build helper to avoid stale parser bindings.
-/
