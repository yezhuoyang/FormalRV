# Compact measured lookup

[Compact.lean](Compact.lean) reads the shared `pplCompactLookup` implementation and
checks that Pinnacle imports the same gadget. It projects the actual innermost
release branch, verifies its repeated wire and record expressions, and lowers it
to the existing recorded AND-release command. The proof reuses
`HoarePPReleaseCoh.release_cell_pair`; it does not introduce a second release model.

The checked channel applies to arbitrary finite complex-amplitude families with
spectators, and retains the fresh measurement record. Separate corollaries retain
earlier independent records and mixtures of classical histories carrying their own
pending phases. The local input conditions require a fresh record, distinct valid
wires, and the released stack bit equal to its two parents' AND. They are not an
assumption that the whole lookup is correct.

The source projections also identify the fixed 16-bit population-count expressions,
the completed mask `m-(2^k-1)`, and the record index. The enabled cleanup guards imply
that this mask has zero lower bits, retains bit `k`, and has at least two factors;
the resulting stack index does not underflow its base.

Six further source facts prove uniqueness of an enabled release site for each
completed mask, interpret the source record expression using `log2`, exclude
singleton completed masks, preserve the highest set bit, establish injectivity of
record allocation, and bound every record expression inside the declared band.
They reuse the shared [record-rank arithmetic](../../../../Arithmetic/PowerProductLookup/RecordRank.lean).
The source contract bounds `2 ≤ w ≤ 16`; no arbitrary-width extension of these
fixed-width expressions is claimed. Allocation injectivity does not by itself
prove that the actual traversal supplies each release with a zero-initialized record.

Two converse facts identify the source's degree guard with the existing population
count and locate an enabled cleanup for each nontrivial mask whose lowest selected
bit is `k`. Its endpoint is `m = s + 2^k - 1`, remains within the width-`w` traversal
bounds for `w ≤ 16`, releases mask `s`, and writes record `cb + recordRank s`.
These are source-guard and index facts; the live-stack value and fresh-record state
at that endpoint still require the traversal invariant.

The shared [fanout proof](../../../../Arithmetic/PowerProductLookup/Fanout.lean)
proves every prefix and the complete parsed `pplWordFanout` call. It preserves
arbitrary coherent labels and updates exactly the selected strided output wires
in the source's reverse bit order. `compact_fanout_is_shared` connects the fanout
definition in this source environment to that existing shared parser binding.

The chronological ledger is now projected from both actual loop bounds and all
three cleanup guards. It preserves source order, proves every selected record is
inside the declared band, and proves no record destination repeats. At every
prefix the next record is absent from the earlier ledger. For an initially clear
record band, the entire unused tail remains supported on zero under the stated
earlier independent-history mixture, including arbitrary coherent amplitudes and
spectators. This result does not assume that the intervening full traversal has
already established that mixture form.

The complete authored inner cleanup loop now has a checked coherent-pair channel.
Its lowering retains every source trip; a channel equality then removes only
skipped trips without reordering the enabled releases. It reuses the existing
`HoarePPReleaseCoh.release_sweep_pair` to clear all selected stack cells and retain
the independent fair records. Record distinctness follows from the actual guards
and rank proof. Quantum index bounds, quantum non-aliasing, preservation of later
parents, fresh record values, and the AND-valued live stack remain explicit local
premises. No implementation or channel-correctness premise is supplied.

Remaining whole-lookup obligations are the live-stack invariant across ascending
masks, composition with the initially clear record band and chronological history,
the fanout accumulation of the ANF word, and external lookup-output phase
corrections. The cleanup layout premises also still need discharge from the source
placement. Record writes are not monotone in their numerical rank; composition now
has an explicit chronological ledger, but no permutation to a numerically sorted
history is claimed. These proofs do not establish the complete Pinnacle algorithm
or a physical resource result.
