import FormalRV.Audit.Beverland2022.Semantic.Bindings.Source
import FormalRV.Audit.Beverland2022.Semantic.Bindings.ArithmeticTransport
import FormalRV.Audit.Beverland2022.Semantic.Preparation.Coset
import FormalRV.Audit.Beverland2022.Semantic.ModExp.LoadedMultiplication
import FormalRV.Audit.Beverland2022.Semantic.Readout.RecycledCell
import FormalRV.Audit.Beverland2022.Semantic.Readout.Geometry

/-!
# Build target `FormalRV.Targets.Beverland2022`

The authored Beverland 2022 translation, imported coherent arithmetic actions, preparation
composition, source-bound feedback/readout cells, and parsed record-allocation bounds.
The full recycled-loop/Fourier composition and
factoring-success theorem remain open. This target does not certify the unavailable Appendix F
Rust/QIR trace, the PSSPC transformation, or a physical resource estimate.

Build with `lake build FormalRV.Targets.Beverland2022`.
-/
