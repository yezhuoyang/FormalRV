import FormalRV.Audit.Zhou2025.Semantic.Bindings.Source
import FormalRV.Audit.Zhou2025.Resource.Logical.PaperModel
import FormalRV.Audit.Zhou2025.Resource.Logical.ToffoliCount
import FormalRV.Audit.Zhou2025.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.Zhou2025.Semantic.Compilation.IdleCadence
import FormalRV.Audit.Zhou2025.Semantic.Validation.PaperPointRequires
import FormalRV.Audit.Zhou2025.Semantic.Compilation.SpecText
import FormalRV.Audit.Zhou2025.Semantic.Compilation.GadgetRows.Theorem
import FormalRV.Audit.Zhou2025.Resource.Runtime.HierarchicalRuntime

/-!
# Build target `FormalRV.Targets.Zhou2025`

The Zhou et al. 2025 logical program (GE2021 arithmetic at Table II's parameters, iterative phase
estimation): the parsed source and its reuse of GE2021's gadgets, the Toffoli count of the parsed
source at the paper point, the paper-model certificate, and the logical stage's success
probability: `Zhou2025.qppm` is the pass chain's compilation of the source, is admitted at every
point of the row's layout, and meets its printed row (additive form `1 − ehTail − 2^{−ehB} − E − L`
and stochastic form `exp(−Λ)·(1 − ehTail − 2^{−ehB} − E)`, at Table II at least `0.0254` per run;
each Toffoli through one `|AutoCCZ>`, as the paper's MAJ and UMA).
The source contract (`Compilation.SourceContract`) is proved by the recycled-window driver's
semantic proof (`Semantic/Composition`, `Driver.source_contract`): the semiclassical readout's records
read GE2021's inverse-QFT distribution on the actual runway family. The parsed `requires` holds at
the Table II point with the RSA-2048 witness, and the source row is instantiated there
(`Validation/PaperPointRequires`). The artifact's spec blocks are the source's, transported by P8
(`Compilation.SpecText`), and every gadget row of the artifact meets its printed located row given
its source row (`Compilation.GadgetRows.Theorem`). `Resource/Runtime/HierarchicalRuntime` pins the
written runtime assumptions and bounds of the layer hierarchy (the full program's longest path,
5.445 days against the paper's 5.57). This target does not certify
the paper's transversal-gate execution, atom movement, decoding, factories or physical resources;
the location counts and rates behind `Λ` are stated inputs.

Build with `lake build FormalRV.Targets.Zhou2025`. After external source edits, use the
repository's source-aware build helper to avoid stale parser bindings.
-/
