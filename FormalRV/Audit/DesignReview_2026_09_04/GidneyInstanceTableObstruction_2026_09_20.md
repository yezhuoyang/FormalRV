# Gidney2025: certified finite-table obstruction

The fixed source tables do not satisfy the modular-power correspondence needed
for the verified factoring instance below. This is now proved against the actual
parsed definitions. It is an arithmetic transcription/data-range obstruction,
not a counterexample to the program's final probability or to the paper.
No program, assertion, outcome bound, or generated artifact was changed.

## What Lean proves

The existing `HoareInstanceCapacity` module now contains ten additional facts:

- `dlog_index_sixteen`: both parsed numeric table families return zero at index 16.
- `base_two_index_sixteen`: `(2^(2^16) mod 765770679491) mod 35597 = 2626`.
- `fixed_factorization_and_log`: 743401 and 1030091 are prime, their product is
  765770679491, their sum minus two is 1773490, and
  `2^1773490 mod 765770679491 = 339015399294`.
- `initial_table_residues`: every prime's first `dg` and `dh` entries have exactly
  the residues of base 2 and base 339015399294, respectively.
- `source_dg_index_sixteen`: the actual parsed `dgAt(0,16)` evaluates to zero.
- `source_first_prime_index_sixteen`: the actual parsed
  `powMod(gpAt(0),dgAt(0,16),pAt(0))` evaluates to one.
- `source_base_two_index_sixteen`: the corresponding parsed modular-power
  expression for base two evaluates to 2626.
- `source_table_power_law_fails`: equality of those two source expressions is false.
- `fixed_log_needs_twenty_two_exponent_bits`: if the authored top precondition
  holds and `ehLogD = 1773490`, then `mx >= 22`.
- `fixed_instance_table_law_impossible`: under those same hypotheses, the
  required power correspondence cannot hold for all indices below `mx`.

Thus restricting the exponent register to the 16 supplied entries cannot connect
this verified factoring logarithm to the present top assertion. Conversely,
adding the desired table equation as a new precondition would make that instance
inadmissible. Neither is a sound completion of its outcome proof.

The fixed logarithm is a verified arithmetic instance, not an assumed source
parameter equation: the current top `requires` does not identify `ehLogD` with it.
No uniqueness of the discrete logarithm is claimed. The proof does not assume
the missing table correspondence, an output distribution, or a success bound.

## Source and proof reuse

`HoareDlogTables.dgAt_app_value` and `dhAt_app_value` already bind the copied
numeric tables to `gDefs` by kernel reduction. `HoarePrimeArithmetic` supplies
the existing parsed modular-power and prime-table interpretation. The new facts
reuse these results and `OutcomesChain.analytic_domain_of_requires`.
Large modular powers use mathlib's proof-producing `reduce_mod_char`, not
`native_decide`, external arithmetic certificates, or a replacement interpreter.
The module's two previous statements and docstrings remain unchanged.

The local paper reference `Library/2505.15917/source/assets/gen/simple_example_code.py`
computes `pow(g,1<<k,N) % p` for every exponent bit (lines 35–36). The author's
`software/gidney2025-code/src/facto/algorithm/prep/_precompute_multipliers.py`
enumerates all windows through `num_input_qubits` (lines 14–16 and 24–33).
Its `_precompute_table1.py` then computes discrete logs of the supplied values.
These references support classifying the finite zero tail as a transcription/
data-range mismatch in the current arithmetic correspondence. They do not
establish a bug in the author's algorithm or prove the whole transcription correct.
Reference files and hashes are retained with this checkpoint.

## What remains

The program's final outcome remains open. The existing ideal bound `>= 1/6`
still supplies a possible `1/24` event-error budget for the authored `>= 1/8`
claim, once a justified circuit-to-reference correspondence exists.

The next source repair must provide tables for the admitted exponent range and
an explicit, satisfiable relation between the instance and `ehLogD`. The selected
prime family must also support the required CRT error analysis: the existing
`fixed_product_below_reference_capacity` theorem already proves that appending
the reference condition `N^m <= L` is inconsistent with the current top guard.
The top-level lookup/vent equations, unapplied third-loop A2 correction, coherent
arithmetic composition, and actual mask/Fourier error estimate remain open.
These issues must be resolved together with the source assertions; they cannot
be hidden behind assumed arithmetic correctness or a final-probability premise.

Existing lower-loop proofs remain valid for their authored assertions. This
diagnosis does not invalidate them or create a requirement to rewrite them.
No whole specification is newly closed: reviewed completion remains Gidney43/52
and the all-paper minimum58/152. The exact all-paper total remains unreviewed.

## Validation

The aggregate passed 4,942 jobs and all 6,675 expected axiom-clean checks,
with no errors or missing checks. All ten new facts and the two existing
instance-capacity facts passed. The existing source parser freshly matched
the top assertion and definitions to their imported counterparts.

The fresh census scanned 32,405 theorem declarations and matched all
332 source bindings. Coverage remains GE2021 36/36, CainXu2026 64/64,
Gidney2025 50/52; these are conclusion-presence counts, not completed proofs.
All 1,537 frozen inputs plus 3 build metadata files were rehashed
across the canonical tree, build snapshot and frozen copy after the census.
The previous checkpoint's 1,540 entries were reviewed: only the intended
existing instance-check module changed. Its previous statements and docstrings
are preserved, and every new Lean line is at most 100 characters.

Lean 4.29.1 used two threads with one cache-mutating build at a time.
Evidence: `compiler/_scratch/gidney-instance-obstruction-20260920/validation.json`,
`census-validation.json`, `statement-preservation.json`, and
`reference-source.json`. Initial failed scratch checks remain diagnostic history;
the passing aggregate and final checks are authoritative.
