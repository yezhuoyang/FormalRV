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

The [Pinnacle lookup proof](../../Audit/Pinnacle/Semantic/Lookup/README.md) binds the
actual parsed release branch to the existing coherent AND-release theorem. It
retains spectators, explicit records and branch-dependent pending phases, and
checks the completed-mask guard invariant. The full traversal, record-freshness
and ANF-output theorem remain open; the finite tests above are not a replacement
for those obligations.
