# Cascade and swap contracts

Historical checkpoint. The swaps are now strengthened in
[CoherentSwapAndPrep_2026_09_09.md](CoherentSwapAndPrep_2026_09_09.md).

Scope: the canonical CainXu2026 and Gidney2025 `.prog` files. **Targeted Lean validation passed: 3,863 jobs, exit 0.**
No compiler or `.qppm` files are changed. Circuit bodies and signatures are retained.

## Changes and proof ownership

CainXu's `cxCascade` now carries the same coherent amplitude-family contract as
Gidney2025. Its complete cross-index separation condition is preserved. The new
`CainXu2026/HoareCascadeContract.lean` transports the existing universal `Block`
proof after checking the parsed fields, reachable definition bodies, and guards.
The lowering selects CainXu's actual gadget. This is a coherent contract including
arbitrary spectators; it is not inferred from basis-state probabilities.

Both sources now state `accYSwapG`'s local word swap explicitly, for arbitrary
positive strides and disjoint in-bounds bands. The single proof owner is
`Audit/HoareSwapContracts.lean`. It derives both child geometries from the parent
guard, consumes the appropriate paper's cascade contract, and composes:

1. `(x, y)` to `(x, y XOR x)`.
2. `(x, y XOR x)` to `(y, y XOR x)` using the reversed cascade.
3. `(y, y XOR x)` to `(y, x)`.

Each intermediate assertion is the next command's actual precondition. Both input
words and arbitrary spectator state survive the handoffs. Source binding and
lowering connect this sequence to each parsed parent gadget. The proof uses the
maintained cascade cell adapter, `Triple.seq`, and the existing bitwise-XOR laws;
it adds no gate, matrix, measurement, or language semantics.

The swap rows are **basis-support contracts**. They do not prove relative phases
between distinct input word pairs. Their state chains are closed at that interface;
coherent swap use in the larger Shor proof is still work. Higher arithmetic callers
still need to consume the newly added swap source rows. This limitation must remain
visible when counting recursive implementation and use coverage.

## Findings

- Shared gadget bodies previously encouraged separate paper-specific arithmetic
  proofs even when the same coherent child contract was already available. The
  definition-transport interface handles this without duplicating arithmetic.
- Same-index wire separation is insufficient for a cascade or a three-cascade
  swap. Both source rows use separation for every pair of indices, including
  interleaved layouts with positive strides.
- Reordering two word assertions at the reversed call is an actual state handoff,
  not a syntactic equality of lists. The proof derives equivalence using the
  existing cell support rule and wire bounds.
- A coherent child specialized at a single amplitude supplies basis support, but
  does not automatically prove coherence of the parent amplitude family. The new
  source comments and this note make that boundary explicit.
- Existing validation of older source bytes does not validate these added rows.
  Fresh binding checks, a checked inventory, and source-preservation comparisons
  are required before marking this continuation passed.

The full Gidney2025 coherent outcome and complete recursive contract coverage/use
remain open. Source presence alone is not counted as semantic closure.

## Validation and remaining coverage

All new local and parsed endpoints pass the axiom checks. Both swap dependency
checks require the source rows, the appropriate paper cascade implementation,
`source_cells`, and `Triple.seq`. Each two-gadget subgraph has checked nested-call
coverage and arity. The final build is `recursive-swap-final-check.log`; all 15
frozen inputs match `recursive-swap-validation-inputs.json`. See
`recursive-swap-validation-status.json` for the exact scope.

The checked three-paper survey reports GE2021: 0 missing source rows; CainXu: 23
(previously 25); Gidney2025: 15 (previously 16). The checked-parser comparison
confirms all gadget bodies, signatures, widths, and program bodies in both edited
files are unchanged. The full `Audit.Hoare` aggregate was not rerun. Earlier
3,745- and 3,858-job results are historical checkpoints for earlier source bytes.

During validation, simplifying a newly reflected local row triggered a Lean
constant-realization error. Explicit unfolding (and removing an unnecessary local
row from a simplifier list) resolved it without changing a claim or adding an
axiom. Failed diagnostic logs remain in the task scratch directory; they are not
reported as successful validation. The coherent cascade module imports only its
coherent proof dependency; the swap module owns the additional basis-support import.
