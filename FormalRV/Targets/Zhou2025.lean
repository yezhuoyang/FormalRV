import FormalRV.Audit.Zhou2025.Semantic.Bindings.Source
import FormalRV.Audit.Zhou2025.Resource.Logical.PaperModel
import FormalRV.Audit.Zhou2025.Resource.Logical.ToffoliCount
import FormalRV.Audit.Zhou2025.Semantic.Compilation.StochasticSuccess

/-!
# Build target `FormalRV.Targets.Zhou2025`

The Zhou et al. 2025 logical program (GE2021 arithmetic at Table II's parameters, iterative phase
estimation): the parsed source and its reuse of GE2021's gadgets, the Toffoli count of the parsed
source at the paper point, the paper-model certificate, and the logical stage's success
probability: `Zhou2025.qppm` is the pass chain's compilation of the source, is admitted at every
point of the row's layout, and meets its printed row (additive form `1 − ehTail − 2^{−ehB} − E − L`
and stochastic form `exp(−Λ)·(1 − ehTail − 2^{−ehB} − E)`, at Table II at least `0.0304` per run)
given the source contract (`Compilation.SourceContract`), which is not yet proved. This target does
not certify the paper's transversal-gate execution, atom movement, decoding, factories or physical
resources.

Build with `lake build FormalRV.Targets.Zhou2025`. After external source edits, use the
repository's source-aware build helper to avoid stale parser bindings.
-/
