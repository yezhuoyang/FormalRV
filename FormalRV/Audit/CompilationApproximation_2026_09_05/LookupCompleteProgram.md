# Complete Lookup program contract

`LookupSpecification.verified_program` combines the original parsed
`Examples/Lookup/Lookup.prog` source theorem with the existing recursive compiler
certificate. Its conclusion covers the **whole canonical `Lookup.qppm` program**:

- an actual execution of the original source, so the source premise is not an
  implication about an unavailable source execution;
- the saved target's full approximation-aware assertion and declared outcome column;
- physical classical-record SSA, read-before-write, zero-origin local resource
  indices and capacity admission for that same target execution;
- the independently parsed retained operation row and its zero synthesis error.

The target spec has no separate `creg` conjunct and says `outcomes none`. Those columns
are completed from their actual parsed syntax. Its quantum assertion, including the
coherent sum and table-dependent XOR, is transported from the source theorem, not
reproved by expanding state vectors. `SpecificationCompletion` is a reusable adapter
for this empty-classical/empty-outcome case and is also used by PauliCall.

## Parameters and execution boundary

The general theorem accepts arbitrary closed parameter expressions and explicitly
admitted layouts. The `family` endpoint discharges those layout conditions for every
depth `d` and width `W`. `LookupSpecificationInputs` proves agreement of all supplied
parameters and array entries, plus the actual parsed source precondition for every
positive `d,W` and supplied table satisfying `T[k] < 2^W` for `k < 2^d`.

The semantic target is **capture-avoiding instantiation of the saved root followed by
closed recursive scoping and fresh allocation**. This is explicit in the theorem type.
It does not claim that the raw symbolic root succeeds in an interpreter that requires
closed recursion tests. Source execution is related back to the original uninstantiated
parsed source by the existing substitution theorem.

For the family, let

```
sites = 3*W*2^d + 39*(2^d-1)
slots = 3*sites
D = 2*d + W + 1 + (2^d-1)
mb = D + sites
M = mb + slots
dim = M + 1
```

`D` is the ancilla base, `mb` the fresh private-record base, and `M` the syndrome wire.
The general theorem exposes their separation inequalities. These VM allocations are
additional to the legacy saved operation-count row; that row does not itself declare
all physical capacities. The source semantic theorem remains a premise, as requested.

## Approximation

The canonical source and target are exact; compiler error and total assertion error
are zero for that row. `LookupApproximateSpecification.verified_program` additionally
uses one fixed source/target execution pair to transport **any inherited source-error
expression**, with total bound

```
epsilon_target = 576^sites * 2^(1+slots) * epsilon_source.
```

The coefficient is conservative and may be large. No claim of tightness is made.
`saved_program` completes all columns of the existing audit artifact
`LookupExplicitError.qppm`, whose explicit allowance uses `epsilon_source = 1/8`.
This artifact is not counted as another program in `Examples/`.

## Coverage accounting

This adds **one** complete canonical Example program endpoint to DJ, Grover and
PauliCall: **four**, conditional on the proved input specs and explicit VM admission.
It does not certify every file in `Examples/`, every gadget row in those files, or any
of the three whole Shor programs. The alternate `LookupLegacy.qppm` is not included in
this new semantic endpoint. Printed verification markers remain reviewable obligations;
their presence alone is never counted as proof.

The aggregate `LookupCompleteProgram.lean` includes the new exact, approximate and
input-boundary proofs, the prior DJ/Grover/PauliCall endpoints, and the accumulated
retained Shor compiler work. Build/source-manifest validation is recorded separately
in `LookupCompleteProgramEvidence/`.

Final validation on 2026-09-11 UTC passed: 9,311 build jobs, all 727 tracked
declarations accepted (16 newly added), 21 audit tests passing, and all 1,096
recorded inputs matching. No missing/rejected declarations or unrecorded inputs
remain. The initially detected concurrent Gidney source edit was incorporated
and its affected dependencies rebuilt before the final successful validation.
