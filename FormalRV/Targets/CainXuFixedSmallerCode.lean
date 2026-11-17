import FormalRV.Audit.CainXuFixedSmallerCode.Semantic.Compilation.ArtifactIsCainXu
import FormalRV.Audit.CainXuFixedSmallerCode.Semantic.Compilation.StochasticSuccess

/-!
# Build target `FormalRV.Targets.CainXuFixedSmallerCode`

The CainXuFixedSmallerCode construction study: Cain–Xu's program lowered to the `[[468, 36, 20]]` canonical lifted-product code.
`ArtifactIsCainXu` shows that the parsed source and logical stage are CainXu2026's, so every CainXu2026
theorem about the artifact holds for them. `StochasticSuccess` restates the baseline's success bound for a run
of the windowed listing, at a block error rate extrapolated for the code. The code, its canonical basis, the surgery windows and the timed
listing are checked by the OCaml compiler, its certificates and the resource VM
(`docs/design/CANONICAL_LP_SURGERY.md`), not by Lean.
-/
