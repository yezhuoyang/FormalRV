# Gidney2025 table range repair, 2026-09-20

The user authorized fixing the certified table-range bug. The edited source replaces
the twelve sixteen-entry decision trees with bounded classical discrete-log sums.
For every natural exponent-bit index `k`, a row searches `0 ≤ e < p-1` for
`gp^e mod p = (base^(2^k) mod N) mod p`, with the original six primes, generators,
`N = 765770679491`, `base = 2` or `339015399294`. Reduction modulo `p-1` makes the
range bound unconditional. For these full-order generators, any existing match is
unique, and the sum returns exactly that match. There is no bit-15 cutoff.

The actual `spec gidney2025` now explicitly requires a matching exponent for
every `i < P, k < mx` in the first table, and every `i < P, k < my` in the second.
These are bounded arithmetic existence assertions. They do not assume a circuit
postcondition, a reference-state equality, or a success probability. The outcome
target remains `1/8`; exponent widths are not capped at sixteen. Existence is
necessary because the author's precomputation rejects zero residues. Unbounded
widths with this fixed prime family can encounter such residues.

## Source fidelity and reuse

The author's `Library/2505.15917/source/assets/gen/simple_example_code.py`, lines
35–36, computes multipliers for all configured exponent bits. The software's
`algorithm/prep/_precompute_multipliers.py` covers all configured input windows,
and `_precompute_table1.py` solves their discrete logs and rejects zero inputs.
The previous checkpoint freezes and hashes these reference files. This repair
addresses the audited transcription's incomplete table data; it is not a paper
bug finding.

The repair uses existing QParamSpec sum, comparison, modular-power and function
evaluation rules. `HoareDlogTables` retains the public table evaluator interfaces
and range bounds used by `HoareDlogValues`, the telescoping proof and the existing
Hoare proofs. Its arithmetic sum is proved equal to the existing source evaluator;
it is not a new interpreter. Generator orders are checked with mathlib's existing
multiplicative-order criterion. No Hoare infrastructure or mandatory callee-use
accounting is added.

The top precondition changes from 53 to 55 conjunction leaves. Its freshly parsed
admissibility witness proves both new arithmetic clauses at its existing context. The
old final-outcome theorem remains open.

## Historical evidence and current checks

The old zero-tail refutation remains frozen in
`compiler/_scratch/gidney-instance-obstruction-20260920/frozen-closure`, together
with its source, successful build, axiom checks and census. The five diagnostic
statements whose conclusions describe that removed zero tail are retired from
the current import closure. The independent factorization, initial-residue,
exponent-width and CRT-capacity facts are retained. New positive source checks
establish that bit 16 returns exponent 4501 and multiplier 2626, replacing 0 and 1.

Lean proves both new arithmetic table domains inhabited at `mx = 22, my = 1`
for every cyclic prime index. These widths accommodate the verified factoring
logarithm `1773490`. This covers all 138 representative entries; it is an
arithmetic admission certificate, not a whole-program success certificate.
The initial-residue regression reuses that proof. The repaired parsed source
gives exponent `4501` and multiplier `2626` at the previously failing bit 16.

The existing `HoareDlogAdmission` module now connects the actual parsed
`resAt` expression to the selected product of the g/h multipliers. Its proof
reuses the existing accumulator telescoping and range results; all table
and scalar facts come from the top QParamSpec precondition. No additional
arithmetic transition or product identity is assumed.

The aggregate passed 4,942 jobs and all 6,690 expected axiom-clean checks,
with no missing checks, errors or hash drift. Source-aware refresh used the
existing build helper: freshly parsed definitions forced their dependents to
rebuild, and four independent source readers were explicitly refreshed. A
direct final parse matched the top assertion and definitions to their imports.

The fresh census scanned 32,469 theorem declarations and matched all
332 bindings. All 1,537 inputs and 3 build metadata files were rehashed
across the canonical tree, build snapshot and frozen closure after the census.
The six intentionally retired old-representation diagnostics remain archived.
The replaced finite-row helper also loses its three generated equation lemmas.
The other public proof interfaces are preserved; the source conjunction-count
pin changes from 53 to 55 and two private evaluator helpers follow the new body.

Evidence: `compiler/_scratch/gidney-table-repair-20260920/validation.json`,
`census-validation.json`, `source-refresh-coverage.json`, `preservation-review.json`,
and `statement-preservation.json`. Lean 4.29.1 used two threads with one
cache-mutating build at a time. The preparation extension below closes two
whole specifications; the table repair alone is a component result.

## Preparation input scope

The same continuation extends the existing `scatterBand` and `gGradientPrep`
proofs to every valid input satisfying their actual local zero-band assertions.
Their existing Hadamard and rotation calculations are reused. The new proof
uses the existing full-zero normalization lemma, support rule, retained-state
composition rule, and command locality. It does not prepare the unnamed wires.
Parameter evaluations and per-wire bounds are derived from each source guard;
the final endpoints combine this proof with each existing parsed-call lowering.
The authored classical clauses and `outcomes none` are discharged too.

The two endpoints and their shared scope adapter passed a combined independent
check, the full aggregate, fresh source bindings and the implementation census.
Their reviewed completion raises the minimum from 58 to 60, with Gidney2025
rising from 43 to 45 of its 52 authored specifications. This is separate from the
component arithmetic table repair.

## Remaining outcome work

The CRT-capacity obstruction is unchanged. The relation of `ehLogD` to the
arithmetic instance, top-level table/vent assertions, the documented A2 readout
correction, coherent approximate-exponentiation composition, and the actual
mask/Fourier event-error bound remain separate work. The existing ideal `1/6`
bound leaves an error allowance of `1/24` for the unchanged source target `1/8`.

Correction recorded 2026-09-21: the A2 readout correction above was already
installed and validated on September 18. The current source and its conditional
step/basis-parent proofs confirm this. Remaining work is coherent parent and
reverse composition, not reinstalling A2. See the [corrected record](
GidneyAddBackInputScope_2026_09_21.md#corrected-remaining-work-record).
