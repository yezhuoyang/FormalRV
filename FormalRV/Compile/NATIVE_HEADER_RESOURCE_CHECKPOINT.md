# Native header resource checkpoint — 2026-09-17

This advances R2/R4 using the actual `Rules1.compile` declarations and native body plans.

The review found that gadget `LogicData` headers came from a count of distinct address
expressions. `HeaderLoop.qppm` visits `data[i]` for `0 <= i < n`; the old metric is the constant
one. The new regression checks that counterexample and requires the emitted gadget and file
data capacity to remain `n`. Headers now use the typed data-family capacity. Physical and
classical capacities continue to use their actual allocator cursors. The redundant totals
walk and its mutable previously-built gadget table have been removed from this path.

`NativePlanHeaders.checkFile` includes the preceding call/measurement/reservation/coverage
checks and associates every root with its actual headers. It checks zero resource entry,
the root data offset, data-family capacity and code, encoded-ancilla capacity, physical
capacity, syndrome/record ceilings, source classical capacity and matching gadget interfaces.
The program data count is `(sourceWidth + k - 1) / k`, with positive `k`.

`root_bound` and `gadget_bound` derive numeric capacity bounds from accepted header checks
for every environment. `data_capacity` proves sufficient rounded capacity for arbitrary
positive `k`. Classical capacities cover two separate address namespaces; they do not sum
the number of record events. Symbolic `max_idx` may conservatively use addition.

The fresh review adds `HeaderLoop` and `HeaderRoundUp` (a custom [[4,2,2]] code with source
width `2*n+1`) to the previous twelve examples. Eleven whole-file mutations alter data,
physical, encoded-ancilla and classical program/gadget headers while preserving the prior
checker. The new gate must reject them. Existing exported theorem interfaces remain intact
as projections of the single strongest kernel decision.

These are declaration bounds relative to source width and checked cursors. They do not yet
prove that every source operand is in range or every allocation is fresh; those are the
next source/allocation obligations. Recursive source admission and local-probe adequacy also
remain open. Gadget family declarations preserve the ambient program interface; this is
not an additional standalone gadget-capacity theorem under unrelated parameter bindings.

Validation logs: `compiler/_scratch/native-headers-release.log`, `native-headers-fresh.log`,
`native-headers-native-suite.log`, and `native-headers-regression.log`. The Lean release target
is the five native-plan control suites and dependencies, not the entire project root.
All 14 fresh plans passed, all 11 header corruptions were rejected, and the targeted Lean
build completed successfully (4067 jobs, including replay). The full OCaml `@test/runtest`
suite also passed. New theorems pass `#verify_clean` with standard Lean axioms only.
