# Swap source spectator scope, 2026-09-18

The two actual `accYSwapG` rows in Gidney2025 and CainXu2026 quantify a coherent
family of both operands, but their kets name only the two strided operand bands.
`HoareSwapContracts.family` and `family_rest` confirm that the parsed contract
describes their marginal. The comment saying “arbitrary spectator state” does
not explicitly specify the joint coherent amplitudes with spectators.

This is a coverage gap under the standing option A requirement: every callee
of a coherent parent must have a coherent row at spectator scope, and that
parent must consume the row. It does not refute the existing marginal row
or the swap circuit. Classify the pending change as a spec scope repair,
not a paper algorithm bug. Do not count the current row as satisfying that
stronger scope merely because the circuit is local or its raw action is known.

Repair both authored rows with a full-dimension spectator sum, retaining
the existing operand-pair sum, for example amplitude
`alpha(s * 2^(2*bits) + z)` and a first writer `|s>_q[0,dim)` before the
operand writers. The corresponding output preserves the same amplitude
and spectator background and exchanges only the two operands. Keep guards,
circuit bodies, outcomes and resource claims unchanged.

The proof must consume the three actual cascade rows at spectator scope.
`HoareCascadeConsume.row_on_superposition` supplies the existing finite-family
consumer. Bind the repaired swap source to that chain, then rebuild its
basis/marginal adapters from the new row and use its coherent consumer in
the third loop's outer swap/readout composition. Recheck CainXu's own binding.

No .prog edit has been applied for this finding. The in-flight readout and
indexed-band validations pin those sources. After the queued installation,
perform the source-aware rebuild, freeze/rehash the aggregate closure,
refresh all authored bindings and the implementation census, and update
the strict row audit. No additional row or paper is certified here.


## Swap spectator chain and consumers checked, 2026-09-18

The independent swap proof package passes 30 clean, seven dependency and six
callee-use gates. It explicitly consumes all three cascade Blocks on arbitrary
full coherent families, proves the two operands exchange while the spectator
background is retained, and derives the complete full-scope Hoare Block from
those child rows. A separate caller adapter consumes that Block on arbitrary
finite coherent families. Fixed-cell callers are derived from the same stronger
row through the existing basis-support rule; they do not invoke its internals.

The proposed source uses amplitude alpha(s + 2^dim*z), with 0<=s<2^dim and
0<=z<2^(2*bits), and names q[0,dim) before the operand writers. This is an
injective reindexing of the full spectator/operand family described above.
The six module drafts and their proof gates are archived in
`tmp/swap-spectator-checked/validation.json`. The read-only check rehashed
514 imported inputs before and after checking; the currently building
aggregate's 1518 source inputs and 3 metadata files were also
rehashed when recording this result. The normal aggregate is still pending.

`tmp/swap_spectator_migration_edits.py` contains the concrete transformations
for both actual source rows, their source-bound proofs, and existing basis
callers. Its dry run checks all expected source fragments and writes no files.
The source repairs are NOT applied: current serial validation pins both sources.
After the inner-range installation, apply the package in the validation scratch,
run the maintained source-aware build for BOTH paper directories, then freeze,
build and rehash the complete aggregate, refresh bindings/census, and install
only checked changes while preserving dirty originals. Update CainXu's changed
dependency gate as included in the transformation.

This is a checked development proof package, not a new authored-row certificate.
There are zero additional closed source rows or complete papers in this result.
The coherent outer swap/readout composition and parent/reverse outcome chain
remain open. No canonical .prog, success bound or .qppm source changed here.
