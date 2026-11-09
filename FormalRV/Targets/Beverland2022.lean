import FormalRV.Audit.Beverland2022.Semantic.Bindings.Source
import FormalRV.Audit.Beverland2022.Semantic.Bindings.ArithmeticTransport
import FormalRV.Audit.Beverland2022.Semantic.Preparation.Coset
import FormalRV.Audit.Beverland2022.Semantic.ModExp.LoadedMultiplication
import FormalRV.Audit.Beverland2022.Semantic.Readout.RecycledCell
import FormalRV.Audit.Beverland2022.Semantic.Readout.Geometry
import FormalRV.Audit.Beverland2022.Semantic.Readout.Preservation
import FormalRV.Audit.Beverland2022.Semantic.Readout.Window
import FormalRV.Audit.Beverland2022.Semantic.Readout.Cycle
import FormalRV.Audit.Beverland2022.Resource.Runtime.HierarchicalRuntime
import FormalRV.Audit.Beverland2022.Resource.Runtime.RerunOnFailure
import FormalRV.Audit.Beverland2022.Semantic.Composition.SourceSuccess
import FormalRV.Audit.Beverland2022.Semantic.Composition.SharedLoop
import FormalRV.Audit.Beverland2022.Semantic.Composition.Chain
import FormalRV.Audit.Beverland2022.Semantic.Composition.Lower
import FormalRV.Audit.Beverland2022.Semantic.Composition.Program
import FormalRV.Audit.Beverland2022.Semantic.Composition.Point

/-!
# Build target `FormalRV.Targets.Beverland2022`

The authored Beverland 2022 translation, imported coherent arithmetic actions, preparation
composition, source-bound feedback/readout cells, exact feedback phase, parsed allocation,
arithmetic/readout preservation interfaces, and the parsed window-reload channel.
The full recycled-loop/Fourier composition and
factoring-success theorem remain open. This target does not certify the unavailable Appendix F
Rust/QIR trace, the PSSPC transformation, or a physical resource estimate.

Build with `lake build FormalRV.Targets.Beverland2022`.
-/
