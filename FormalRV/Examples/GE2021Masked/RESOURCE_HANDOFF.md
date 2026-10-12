# Next composition boundary

Current proof-binding target: `contracted.sysprog`.
The optional production relative printer preserves local expressions before appending
the helper bases. It does not use the saved proof file to compile a body. The resulting
helper matches all 2,506 lines of the saved declaration modulo whitespace.

The resource VM validates the earlier `outlined.sysprog` and the proof-aligned
`contracted.sysprog` with the same figures: 4,452,382 operations, 733 dynamic calls
(three preparations), 4,604 qubits and the 268,775,085 ns horizon as run-time bound.
Four broken preparation boundaries on copies of `outlined.sysprog`
(a wrong returned range, a smaller private reservation, a removed encoder route and
a removed decode) are all validated by the resource VM, which counts the last two
in `gate_without_route` and `syndrome_never_decoded`; the rules are among those
listed in `docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`.

Earlier candidate: `outlined.sysprog`, emitted by the production compiler's explicit
`--outline-preparations` option from the unchanged QEC input; `outlined.sysspec` holds
the authored preparation claim of `relocated.sysprog`.
All three preparations are now calls to one generated returning helper. The inline
file stays unchanged. Output size: 25,656,672 -> 3,765,973 bytes. The helper body has
2,500 source nodes and retains both preparation and maintenance loops.

`compiler/lib/preparation_outline.ml` matches complete regions symbolically after
release placement and scheduling. All operation fields and nested control structure
are compared; no witness drives a match. `Ancilla_prepare.allocation` recognizes the
complete batched-request constructor for the sole domain-dependent comparison:
translation across an inclusive endpoint's natural subtraction. Mutation controls reject
changed endpoints, allocation metadata, counts, clocks, record bands and loop periods.

The earlier prefix-spelling file remains historical VM evidence. The same six
surgery-protocol obligations remain.

Use the entire `cPrepMasked` body here as the next admission/proof target. Do not
construct another unrelated two-preparation control.

The active bit body comprises three Y+ preparations and six product-measurement
protocols, followed by the authored frame updates. The same pattern occurs in
`cxCascade` in the paper QEC input: control/target address expressions and the
enclosing mask differ. The useful reusable boundary is therefore the complete
controlled-X implementation with parameterized control, target and private-frame
bases. Prove those local protocols once, then transport addresses and compose the
mask/outer loop. Keep the loops and saved preparation/extraction contracts intact.

Two concrete compiler issues were found while reaching this body:

1. Distinct-parent widths before/after adding `rv_database` were equal but rejected.
   `Index_equivalence.equal` now admits this conservative arithmetic equivalence.
2. The original call span omitted a delayed zero-duration release. Its last release
   occurred at 268,467,960 ns outside the declared 268,300,030 ns interval.
   Nonrecursive gadget spans now include the generated release horizon. The
   calculation visits only release boundaries and uses shared expression
   memoization; it took 0.343 CPU seconds for the paper body.

The release-span repair leaves the existing recursive closed-form span branch
unchanged. Reconciliation of recursive return horizons remains an explicit review
obligation before certifying the paper's recursive arithmetic families.

The current full-gadget specs are deliberately loose admission candidates. The
program's zero runtime lower candidate is not the intended final lower theorem.
Its meaningful lower bound must be composed from mandatory service work and the
source dependency structure. The two extraction interfaces are now emitted; the
resource VM does not read interface clauses. Only the full
`cPrepMasked` public interface remains at this component boundary.

The resource VM validates small controls built from the actual emitted helpers with
explicit caller allocation/release, and a positive decoder-latency sensitivity
check. It also validates the three false-interface controls, because it does not
read `resource_interface` clauses, a rule listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. For the full caller it still
gives 4,604 qubits and a 268,775,085 ns reservation horizon.
Repeated-call controls also distinguish 2,184-bit atomic decode admission from
2,912-bit refusal under the same 192 bits/us capacity and 12,000 ns latency.
The latter succeeds with a parametric 15,167 ns input-transfer reservation.

The default compiler path still expands each `PrepState PSYPlus`; the checked opt-in
`--outline-preparations` path now replaces exact symbolic matches with the returning
helper. Its public contract accounts for allocation ownership, ready outputs, record
ranges, routing, decoding and internal maintenance. Use the current contracted file
for the next composition step, rather than returning to inline preparation proofs.

A finite comparison of 2026-09-19 checked all three real preparation regions against
`prepareYReturn`, comparing every execution field in original source order. At the
active witness the `(ancilla base, syndrome base, entry ns)` triples were:
`(0, 2696922, 0)`, `(177743, 2795204, 70201300)` and
`(375142, 2932798, 159590065)`. Each region had 2,500 source nodes, expanded to
166,867 instructions, and lasted 11,396,320 ns.
That earlier comparison is finite-witness evidence only.

The resource VM validates zero trips and one/two inactive bits using the same
compiled parametric body. Zero trips reserve zero time. Inactive bits execute no
instructions, but the compiler's uniform gadget bound currently retains positive
call reservations. This is scheduling slack, not an executed-gate cost. Preserve
that distinction when tightening contracts.

A VM refusal identifies the next actual resource failure, and a validation must not be
described as a completed gadget proof.
