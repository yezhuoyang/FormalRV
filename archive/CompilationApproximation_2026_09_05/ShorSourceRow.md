# Shor's source premise, in the shape a compiler endpoint consumes

Every whole-program endpoint on this lane is stated as

    (∀ S, PendingCompiler.SourceAt … src S → the parsed source row holds of S) → the target row

and `PauliLadderSources` supplies that antecedent for the four Pauli programs out of their
`Examples/<Rung>/Proof.lean` theorems. `ShorSourceRow` does the same for `Shor.prog`.

## What made it cheap

`PendingCompiler.SourceAt gs f ae dim env off c S` unfolds to

    (elabAt gs ae f env c).toBaseCom ae dim env off = some S

which is character for character the `hC` hypothesis that **both chained Shor rows already take**
(`ChainShor.shor_correct_via_chain` and
`ChainOutcomes.vanillaShor_outcomes_via_chain_at_blockCtx`). The compiler lane's source premise
and the semantic lane's lowering hypothesis are therefore the same proposition, and
`sourceAt_is_the_rows_lowering` records that as `Iff.rfl`. No transport was needed.

What the file adds is the discharge of everything *else* those rows ask for, at the block's own
`blockCtx`:

- the `ShorGrounding`, which is a theorem there (`ReqDecode.shorGrounding_at_blockCtx`), not a
  hypothesis;
- the six `SExpr.evalF` readings, assembled off that grounding through the `valN_*` rail exactly
  as `ReqDecode.shor_correct_from_the_parsed_requires` assembles them;
- `rev(bits, 1)`'s value, which is a `define` and so has no grounding field —
  `Modexp.shor_R_is_revN` supplies it, with the fuel shuffle `ChainOutcomes.shor_hterm_via_chain`
  already performs, hoisted here as `rev_reading` so both rows can use it.

## What it concludes

`shor_source_columns` derives **both** parsed columns of `Shor.prog` — the quantum row
(`specTriple`) and the outcome row (`specOutcomesOf`) — from the single `SourceAt` premise. The
only remaining side conditions are the block's own `requires` as ℕ inequalities
(`1 ≤ bits`, `m + 4·bits + 3 ≤ rec`, `rec + 2m ≤ dim`, `1 < N`, `2N ≤ 2^bits`,
`(a·ainv) % N = 1`, `∀ j, N ≠ 2^j`) and two fuel floors (`bits + 2 ≤ Fs`, `2m + 7 ≤ Fs`).

`source_is_the_corpus_row` and `defs_are_the_corpus_defs` pin the compiler-side parse against the
corpus row by `rfl`. They are not decoration: `ShorClauseTransfer` binds `Shor.prog`
independently of `Audit/Vanilla/Proof.lean`, so without them the columns would be about a second
parse of the same bytes and a divergence would go unnoticed.

## Anti-vacuity

Three ways this could be green and empty, each with a witness:

- `source_premise_inhabited` — the premise holds at the smallest setting the block's own
  `requires` admits (`m=4, bits=3, N=3, a=2, ainv=2, rec=19, dim=27`), on a command with
  operations in it;
- `shor_columns_at_the_smallest_legal_setting` — **both columns actually fire there**, so the
  numeric hypotheses are simultaneously satisfiable rather than contradictory;
- `source_premise_pins_the_command` — the premise determines `S` uniquely, so the columns are
  about the program's own command and not an arbitrary one that happens to satisfy the spec.

## Scope — what this does NOT establish

This is the **source half only**. It says the parsed `Shor.prog` specification holds of the
program's own elaboration. It says nothing about the compiled `Shor.qppm`, whose quantum and
outcome rows still have to come through the production route.

`ShorClauseTransfer` separately transports the target's clause *text* (`SameClauses`, the emitted
approximation annotation, and the idle-band cleanliness column). The two halves are still
unjoined: joining them needs a `Generated` for Shor, which needs the draft layer to be able to
emit a `Circ.embed`.

All eleven declarations pass `#verify_clean`; the module builds at 3,892 jobs.
