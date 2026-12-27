# Verifier: the proof gate and the Shor obligation

[FormalRV](../../README.md) · [Contract](../Contract/README.md) · [Shor](../Shor/README.md) · [Conventions](../../docs/reference/CONVENTIONS.md)

`ProofGate.lean` defines `#verify_clean`, the command the whole library uses to record that a result is
proved without `sorry` and with only the standard axioms. `ShorSpec.lean` states `VerifiedShorOnCode`, the
obligation a complete Shor implementation on a CSS code must inhabit. `FormalRV/Verifier.lean` imports both.

## Example

```lean
import FormalRV.Verifier.ProofGate

theorem clean_example : 1 + 1 = 2 := rfl
#verify_clean clean_example
```

The command collects the declaration's transitive axioms and fails the build unless every one is in
`allowedAxioms` (`propext`, `Classical.choice`, `Quot.sound`); `sorryAx`, any project `axiom` and the
axioms behind `native_decide` are rejected. In the editor an accepted declaration is reported with the
axioms it uses; a build prints nothing for it unless `set_option verify_clean.verbose true`.

The gate checks a proof's dependencies only. A clean proof of `P → Q` still leaves `P` to its
caller, and the gate does not say that `P` describes the paper or the hardware: read the statement together
with the gate's result.

## Layout

| File | Holds |
|---|---|
| `ProofGate.lean` | `allowedAxioms`, `#verify_clean`, its dual `#verify_rejects` (succeeds only when the declaration would be rejected, for testing the gate) and the option `verify_clean.verbose` |
| `ShorSpec.lean` | `ShorTarget` (`N` odd, composite, greater than 1), `LogicalShorSucceeds` (success probability at least `κ / (log₂ N)^4` with a verified modular-multiplication oracle), `OracleRealizedOnCode` (each oracle realized by a physical `Gate` circuit through an encoding isometry), `VerifiedShorOnCode` and `verified_guarantees` |

No module inhabits `VerifiedShorOnCode` yet; the paper audits state their results by their own theorems
([Audit](../Audit/README.md)).

## Check

```sh
lake build FormalRV.Verifier
lake test
```

`lake test` builds the tests under `FormalRVTest/`. `FormalRVTest/Verifier/ProofGate.lean` is the gate's:
a clean proof is accepted, and an axiom, a theorem proved from it and a `sorry` are rejected. The test is
outside the library because the library itself declares no axiom and contains no `sorry`. Other modules
use `#verify_clean` in place, after the theorem it checks, so their own build is the check.
