# Reusable recursive QROM operation rows

Seven actual saved operation rows now have certificates using one binary-recursion proof.
This milestone covers measurement, frame-update, T-state, and pending-synthesis fields.
It does not certify the files' quantum assertions or physical capacity.

| Saved file | Certified units |
| --- | --- |
| `Examples/Lookup/Lookup.qppm` | `unaryQROMSegCoh`, `unaryQROMCoh`, `program` |
| `Examples/Lookup/LookupLegacy.qppm` | `unaryQROMSegCoh`, `unaryQROMCoh`, `program` |
| `Audit/CainXu2026/CainXu2026.qppm` | `unaryQROMSegCoh` |

The endpoints are in `RecursiveQromSavedRows.lean`. The two `program` endpoints cover each
entire Lookup program in the retained-call resource semantics. They are not two additional
fully verified quantum program specifications.

## Explicit parametric bounds

For arbitrary natural `d` and `W`, the segment and wrapper rows state these upper bounds:

```text
meas     = 6*W*2^d + 79*(2^d - 1)
frame    = 8*W*2^d + 82*(2^d - 1)
magicT   =           7*(2^d - 1)
synthEps = 0
bound    = upper
```

Each Lookup program adds one to `frame` for its initial frame update. The existing
expression printer leaves a harmless `0*W*2^d` in the T expression. All seven parsed
rows evaluate to the proved natural bounds at **every specification fuel, including zero**.
No bound on `d`, recursive unfolding budget, or finite parameter sampling is used.

The previous Lookup segment, wrapper, and program rows had fixed T values 49, 21, and 7,
respectively; the Cain/Xu segment row had 3,577. The program rows also used `bound: unknown`,
which the strict resource reader correctly refused. The replacement rows are explicitly
parametric and explicitly upper bounds. This milestone proves the replacement bounds;
it does not provide a separate formal lower-bound refutation of every old row.

## What the reusable proof checks

`QParamSpecPPM/BinaryRetainedResources.lean` defines a local `Capsule`. Its obligations are:

- The actual root is `if depth != 0` with the stated recursive and leaf bodies.
- The leaf is supported and reserves the stated width-dependent resources.
- Every retained call in the recursive spine has the actual self-callee name and arity.
- Actual zipped argument binding decreases depth by one and preserves width.
- The recursive body reserves its local overhead plus twice the child budget.

`Capsule.budget` proves the bound on all finite resource executions by depth induction.
`Capsule.exists_run` separately constructs a finite resource-execution witness. Both reuse
the existing first-match gadget lookup and actual call-binding semantics. There is no rule
giving an unresolved call zero cost. Unresolved synthesis and unsupported magic species
are refused by the supported-fragment check.

Each of the three actual gadgets in `RecursiveQromClients.lean` now needs this proof line:

```lean
  qppm_binary_capsule (⟨6, 8, 0⟩ : Cost) overhead (⟨79, 82, 7⟩ : Cost)
```

The tactic constructs ordinary proof terms for all local obligations. It does not use
`native_decide`, add an axiom, or assume the supplied costs. Lean checks the costs against
the reflected body. The recursion induction is shared, not copied into each client.

`LookupRetainedResources.lean` checks the two actual wrapper calls and two whole programs.
It composes the callee certificate and the initial frame cost without unrolling recursion.
`BinaryResourceRows.lean` connects this result to the strict reader's actual saved row.
Each endpoint requires only agreement between the operational environment and specification
context for natural parameters `d` and `W`; unrelated complex specification variables are
not forced to be natural numbers.

The finite resource witness is not a proof that a quantum outcome has positive probability.
Resource projection does not check operand validity, read-before-write, SSA, or admission.
Those obligations cannot be inferred from these certificates.

## Approximation boundary

The local supported fragment contains no pending synthesis instruction. Its operation
summary has proved `synthEps = 0`; `RetainedOperationCertificate.error_at` exposes the
corresponding written error-budget inequality for compiler error zero. This does not prove
zero total quantum error or remove inherited source error. Approximate quantum assertion
transport, including source error plus compilation error, remains a separate proof.
The earlier generic scalar summary supports nonzero budget expressions, but this milestone
does not establish recursive approximate quantum semantics for these QROM programs.

## Generation, byte preservation, and reproduction

From the coherent Lake workspace:

```text
lake env lean -M 8000 --run FormalRV/Audit/CompilationApproximation_2026_09_05/GenerateRecursiveQromRows.lean
```

This reuses the proved capsule data and existing expression printer to emit
`RecursiveQromRows.json`. From this audit directory, `python apply_recursive_qrom_rows.py`
replaces only the seven selected resource lines. The helper validates all targets before
writing, refuses duplicate or missing rows and newline injection, preserves other bytes,
and makes no change on reapplication. It is an editing helper, not a proof oracle.

`RecursiveQromRowsRepair.json` records the original/replacement lines and before/after file
hashes. Reversing exactly those seven replacements recovers all three original hashes;
the instructions, quantum clauses, verification directives, and all other bytes are
unchanged. No `.prog`, `.qec`, or `.sysprog` is changed by this milestone.

The aggregate now imports all seven saved-row proofs. `snapshot_reusable.py` stamps the
actual external inputs before compilation, so changed `.qppm` rows invalidate their readers.
`validate_checked_calls.py --milestone recursive-qrom-rows` checks the aggregate result,
all 38 new guarded exports, and every actual target input against the snapshot.

## Validation

**Validated at 15:18:18 UTC on 2026-09-09:** the aggregate passed all 9,205 jobs. All 38 new
guarded exports were accepted with standard axioms only, including all seven saved-row
endpoints. All 1,001 actual target inputs match the checkout and private build. There are
no missing/rejected exports, unrecorded inputs, unresolved paths, or private/target mismatches.

The focused target passed 4,026 jobs. Seventeen Python tests pass. Regeneration is
byte-identical, reapplication changes nothing, and reversal of exactly the seven row edits
recovers the three original file hashes. See `RecursiveQromRows.validation.json`,
`RecursiveQromRows.tests.log`, `RecursiveQromRows.preservation.json`,
`RecursiveQromRows.generation.log`, and `ReusableCompilation.build.log`.

The broader 2,468-input freshness inventory records two concurrent checkout edits outside
the proof target: `FormalRV/Audit/GidneyEkera2021/Semantic/Arithmetic/PhaseProducts/MaskedPhaseFlips.lean` and
`FormalRV/Audit/Semantic/Shared/Composition/Hoare.lean`. They remain visible in both the freshness log and validation
report; the broader freshness command reports a mismatch while target validation passes.

The previous validated checkpoint is preserved under
`ReusableCompilation.before-recursive-qrom-rows.*` and
`QromSummary.before-recursive-rows.validation.json`.

## Remaining work

Whole-program Examples/Shor quantum semantics, recursive approximate assertion transport,
full read-before-write/SSA/capacity admission, the other saved rows, and the remaining
physical resource fields are still open. Summary discovery and application are currently
an explicit certified postpass; the general compiler emitter does not automatically select
these binary certificates for every new gadget.
