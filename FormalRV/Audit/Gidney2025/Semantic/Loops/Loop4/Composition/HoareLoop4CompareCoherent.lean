import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4Compare

/-! RETIRED 2026-09-16.  `parsed_framed_sum` bound the comparator's polarization rule
(`HoareCompareCoherentUse.framed_sum`) to the fourth-loop call.  The comparator's row is at
spectator scope now (`HoareCompareCoherent`): the fourth-loop call consumes it directly —
`HoareLoop4Compare.parsed_contract` (the row under its binders at `base := accBase`) and
`HoareLoop4Compare.parsed_family_marginal` (the row at the collected amplitude of any admitted
coherent family, through `HoareCompareInput.source_family`).  Nothing imports this module. -/
