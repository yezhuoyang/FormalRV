# Gidney2025: a proved margin for approximation error

The ideal integer-label EH distribution now has nonzero good-event probability
at least `1/6`, under the same parameter assumptions as the existing `1/8`
theorem. Gidney's parsed parameter guard supplies those assumptions. The actual
program outcome remains open; no whole source specification is newly closed.

## Mathematical change

Write `Q = 2^(ell+m)` and `K = 2^ell` for the reference register sizes. The existing
`ehBe` fibres contain those `b < K` for which `0 <= e + b*d < Q`. The overlap
for a pair of indices `b,c` has exactly `Q - d*abs(b-c)` integer labels.
Double-counting pairs within each fibre therefore gives the exact identity

```
sum_e card(ehBe(e))^2 = Q*K^2 - d*(K^3-K)/3.
```

Since `d < 2^m`, this is at least `(2/3)*Q*K^2`. The existing constructive
interference inequality gives a good-pair probability of at least `1/(3*Q)`.
At zero centred residue the phases agree exactly and give at least `2/(3*Q)`.
The existing good-first-word count is at least `Q/2`; its nonzero witness `2^m`
supplies the extra term needed when first word zero is excluded. The resulting
full nonzero good-pair event has mass at least `1/6`.

The new arithmetic is in `FormalRV/Shor/CFS/EkeraFibreEnergy.lean`. It proves
overlap counts and a second moment of the existing fibres; it defines no new
interpreter, probability semantics, or Hoare rule. `NonzeroSuccess.lean` reuses
its existing event-summation proof with the improved per-pair estimate. Its old
public statements and docstrings are preserved; the old `1/8` results follow as
corollaries, rather than retaining a second copy of the summation argument.

`OutcomesChain.ideal_success_mass_ge_sixth` instantiates the strengthened theorem
using the already-proved extraction of Gidney's parsed `requires`. The existing
`ideal_success_mass_ge_eighth` interface is also preserved as a corollary. The
previous exact source-event and actual-output-density equivalence is reused.

## What this permits, and what remains

The reference success bound exceeds the authored bound by `1/24`:
`1/6 - 1/24 = 1/8`. Proving that the implemented circuit loses at most that much
event probability would suffice for the numerical part of the final outcome.
No such circuit error bound is assumed or proved by this continuation.

The remaining work includes the top-level arithmetic and vent table conditions,
the fixed-instance relation to `ehLogD`, the actual coherent arithmetic channel,
and a justified CRT/mask/truncated-readout error estimate. These conditions must
be established from explicit source assertions, not introduced as an assumed
final probability. No `.prog` or `.qppm` is changed, and the authored `1/8`
outcome is unchanged. No paper bug or counterexample is claimed.

The maintained `Basis/PureEventDistance.lean`, `Basis/MixedEventDistance.lean`
and `ProgramAdapters/SignedMaskedState.lean` already supply event-error transport
and masked-state support results. Their circuit-specific inputs remain to be
proved; this continuation adds no replacement distance or masking framework.
For normalized pure states, the existing `born_event_sub_le_sqrt` makes squared
vector distance at most `1/576` sufficient for the `1/24` event-error budget.
Using the mixture rule also requires proving its common-weight and branch
normalization hypotheses for the actual circuit.

Gidney remains at 43/52 individually reviewed complete specifications, with the
exact total unknown. The all-paper reviewed minimum remains 58/152. This is
progress on an analytic dependency, not a new complete program proof.

## Validation

The aggregate passed 4,942 jobs and all 6,665 expected axiom-clean checks,
with no missing checks or errors. The fresh census scanned 32,390 theorem
declarations and matched all 332 source bindings. Positive-conclusion coverage
is unchanged: GE2021 36/36, CainXu2026 64/64, Gidney2025 50/52. These are
coverage counts, not complete-specification counts. The existing fresh parser
check matched the top specification and definitions to their imported values.

All 1,537 frozen inputs and 3 build metadata files were rehashed across
the canonical tree, build snapshot and frozen copy after the census. The prior
checkpoint's 1,539 entries were also reviewed: only the two intended existing
Lean modules changed, and the fibre-energy module is new. Prior public statements
and docstrings are preserved. Lean 4.29.1 used two threads and one build at a time.

Evidence: `compiler/_scratch/gidney-outcome-margin-20260920/validation.json` and
`census-validation.json`. Existing freezing, axiom-check and census tools were reused.

## Next instance check: exploratory evidence only

An integer-arithmetic probe of the six authored `dgRowi(0)` and `dhRowi(0)`
entries reconstructs CRT values `g = 2` and `h = 339015399294`, with
`N = 765770679491`. The candidate `d = 1773490` satisfies `g^d mod N = h`;
the factor candidates `743401` and `1030091` multiply to `N` and sum to `d+2`.
These are numerical observations, not Lean-certified source-instance bindings.

This candidate `d` needs 21 bits. Binding `ehLogD` to it under the current guard
would force `mx-my >= 21` and `mx >= 22`. The authored `dgRowi`/`dhRowi` tables
provide only entries 0 through 15, then return zero. At prime 35597 and index 16,
the zero exponent produces residue 1, whereas the candidate base-two instance
requires `(2^(2^16) mod N) mod 35597 = 2626`. This is a candidate transcription
or data-range issue to certify before propagating an instance assertion through
the circuit. It is not a proved failure of the program's outcome or of the paper.

Evidence: `compiler/_scratch/gidney-outcome-margin-20260920/instance-probe.json`.
No table, parameter guard, or source assertion was changed on this evidence.
The existing proved CRT-capacity obstruction in `HoareInstanceCapacity` also
remains: adding the reference condition `N^m <= L` to this fixed instance would
make the present guard unsatisfiable, so it cannot repair the outcome proof.
