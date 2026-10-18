# Power-product lookup

The authored [source stage](powerproduct.prog) contains the existing constant write and word fanout, plus `pplCompactLookup`. The latter XORs an ANF table into a word while retaining the address and returning its `w-1` stack qubits to zero. The table contains ANF coefficients, not truth-table entries.

The compact lookup visits nonempty subset masks in ascending order. A mask of degree at least two uses one Toffoli to form its monomial. Completed subtrees are measured in the X basis; a conditional CZ corrects the parent controls and a conditional X resets the measured wire. This uses `2^w-w-1` Toffolis and the same number of measurements. Its internal corrections do not consume the caller's output word: measuring that word later still requires its usual lookup phase correction.

The implementation uses the existing arithmetic, loops, measurements and record guards. Its explicit `w ≤ 16` contract bounds the fixed binary digit expressions used for stack indices. No new source syntax or recursive evaluator is introduced. The Clifford resource column is the all-guards-taken bound, including the measurement corrections; it is not a claim that every outcome takes every correction.

`compiler/analysis/system_sensitivity/pinnacle_lookup_cases.ml` reads the actual stage through the compiler, checks source admission and `.qppm` parsing, and tests 10,240 signed Kraus-operator columns: every two-bit-output ANF table at address width two and four tables at width three, all address/output basis inputs and all measurement branches. Checking the signed columns establishes the tested coherent maps, including complete stack cleanup. A missing-CZ negative control fails. Structural count and workspace checks cover widths 1 through 8. These finite tests are not a general Lean correctness theorem.

From `compiler`, with the repository's OCaml environment available:

```text
dune exec analysis/system_sensitivity/pinnacle_lookup_cases.exe
```

The source's marginal measurement specification applies for `2 ≤ w ≤ 16`; the zero-measurement width-one case is additionally covered by the structural regression.

[Fanout.lean](Fanout.lean) proves the coherent action of the actual
`pplWordFanout` call and every prefix of its descending bit loop. It reuses the
existing parsed gadget binding and strided leaf theorem, preserving arbitrary
complex amplitudes and spectator wires. The output stride must be positive, its
wires must fit the dimension, and the control must be distinct from every output
wire. These fanout results do not require the compact lookup's 16-bit address bound.

[RecordRank.lean](RecordRank.lean) defines the compact record rank
`n-2-log2(n)` and proves strict increase on positive masks that are not powers of
two. The [Pinnacle lookup proof](../../Audit/Pinnacle/Semantic/Lookup/README.md)
connects that arithmetic to the source's fixed-width expressions: enabled release
sites have distinct record indices, and those indices stay in the declared band
for `2 ≤ w ≤ 16`. It also binds the parsed release branch to the existing coherent
AND-release theorem, retaining spectators, explicit records and pending phases.

The complete live-stack traversal, initial record-state and chronological-history
composition, and ANF-output theorem remain open. In particular, record writes are
not in ascending rank order. The component proofs and finite tests above do not
replace those whole-lookup obligations.
