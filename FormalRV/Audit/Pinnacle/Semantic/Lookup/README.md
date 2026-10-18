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

Remaining whole-lookup obligations are the stack invariant across ascending masks,
the validity and freshness of every record index, the fanout accumulation of the
ANF word, and composition with external lookup-output phase corrections. The source
contract bounds `2 ≤ w ≤ 16`; no arbitrary-width extension is claimed. These proofs
do not establish the complete Pinnacle algorithm or a physical resource result.
