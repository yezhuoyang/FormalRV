import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4Compare

/-!
# Fourth-loop comparator coherent-use module without declarations

This module declares nothing. The fourth-loop comparator call consumes the comparator's spectator-scoped row
(`HoareCompareCoherent`) directly: `HoareLoop4Compare.parsed_contract` supplies the row under its binders at
`base := accBase`, and `HoareLoop4Compare.parsed_family_marginal` applies it at the collected amplitude of any
admitted coherent family, through `HoareCompareInput.source_family`.
-/
