import FormalRV.Audit.CainXuFixedFixCode.Semantic.Compilation.ArtifactIsCainXu

/-!
# Build target `FormalRV.Targets.CainXuFixedFixCode`

The CainXuFixedFixCode construction study: Cain–Xu's program lowered to LP24 with its canonical logical basis.
`ArtifactIsCainXu` shows that the parsed source and logical stage are CainXu2026's, so every CainXu2026
theorem about the artifact holds for them. The code, its canonical basis, the surgery windows and the timed
listing are checked by the OCaml compiler, its certificates and the resource VM
(`docs/design/CANONICAL_LP_SURGERY.md`), not by Lean.
-/
