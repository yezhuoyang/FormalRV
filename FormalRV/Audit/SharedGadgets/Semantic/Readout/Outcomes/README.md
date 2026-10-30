# Shared gadgets: Readout/Outcomes

[Back to the shared gadgets' semantic index](../../README.md)

The readout events and their probabilities.

- [HoareIdealOutcome](HoareIdealOutcome.lean): the nonzero good-pair event of the ideal inverse QFT has
  probability at least 1/8 (`ideal_iqft_selected_ge_eighth`).
- [HoareRecoverOutcome](HoareRecoverOutcome.lean): a recoverable outcome with probability at least `1 − ehTail`
  (`ideal_iqft_recoverable_ge`).
- [HoareReadoutEvent](HoareReadoutEvent.lean): the words of the readout event (`readStart`, `firstWord`,
  `secondWordNE`).
- [HoareRecoverEvent](HoareRecoverEvent.lean): the recoverable event and its bound (`eventRec`, `recBound`).
- [HoareSuccessRequires](HoareSuccessRequires.lean): the factoring and period clauses of the top `requires`
  (`factorN`, `primeClause`, `periodClause`, `period_guard_of_clause`).
