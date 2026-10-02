# FormalRV/Verifier — the repo-wide proof-gate: a Shor-on-LP-code spec and the `#verify_clean` enforcement macro

## Purpose

Two tiny files that the whole repo leans on (429 `import FormalRV.Verifier*` lines across 427 modules). They fix, once, *what counts as a correct-and-complete submission* and *how the build enforces it*:

- **`ProofGate.lean`** defines `#verify_clean`, the axiom-clean build gate used ~4650 times repo-wide.
- **`ShorSpec.lean`** states the airtight, user-fixed obligation for a verified Shor implementation on a user-supplied LP (qLDPC CSS) code — no vacuous `:= True` fields, so it cannot be faked.

This is the *contract layer*: set the spec first, build the construction second, and the gate decides acceptance.

## What `#verify_clean` checks

`#verify_clean foo` (an `elab` command in [ProofGate.lean](ProofGate.lean)) runs `collectAxioms` on `foo` and ACCEPTS iff its transitive axiom set is a subset of `FormalRV.Verifier.allowedAxioms = [propext, Classical.choice, Quot.sound]`. Anything else — `sorryAx` (an incomplete proof) or a project `axiom` — makes it throw an **elaboration error and fail the build**. This is exactly the repo's definition of **kernel-clean** (GLOSSARY §3). The dual `#verify_rejects` is a regression check: it succeeds only when a decl *would* be rejected, so the gate's rejection behaviour can be tested without breaking the build (see the self-tests at the bottom of the file: `clean_example` accepted, `unproven_fixture` rejected).

## Canonical entry points

- The gate: `FormalRV.Verifier.allowedAxioms` and the `#verify_clean` / `#verify_rejects` elaborators — [ProofGate.lean](ProofGate.lean).
- The obligation: `FormalRV.Verifier.VerifiedShorOnCode` (structure) — [ShorSpec.lean](ShorSpec.lean). Read its fields first: `code_valid` / `code_qldpc` / `logical_valid` / `N_target` (decidable input facts) and `succeeds_on_code`, which bundles `LogicalShorSucceeds` (real `probability_of_success ≥ κ/(log₂N)⁴` on a `ModMulImpl` oracle) with `OracleRealizedOnCode` (a concrete physical `Gate` circuit realizing each logical oracle through an encoding isometry — a matrix equation, not a placeholder).
- The non-vacuity extraction: `FormalRV.Verifier.verified_guarantees` — [ShorSpec.lean](ShorSpec.lean) — is itself `#verify_clean`, proving any submission yields real guarantees.

## Map

- **[ProofGate.lean](ProofGate.lean)** — `#verify_clean` / `#verify_rejects` macros, `allowedAxioms`, self-tests.
- **[ShorSpec.lean](ShorSpec.lean)** — `ShorTarget`, `LogicalShorSucceeds`, `OracleRealizedOnCode`, `VerifiedShorOnCode`, `verified_guarantees`.
- **[../Verifier.lean](../Verifier.lean)** — folder aggregator (imports both).

## Naming

Namespace is `FormalRV.Verifier`. The `#verify_clean` gate *is* the mechanical definition of **kernel-clean** used throughout the repo — see the load-bearing audit vocabulary (Real / Faithful / Measured / Weld / Phys / …) in the repo-root [GLOSSARY.md](../../docs/reference/GLOSSARY.md) (§3 defines kernel-clean and points here).

## Related

- **[../QEC/Logical.lean](../QEC/Logical.lean)**, **[../Shor/VerifiedShor.lean](../Shor/VerifiedShor.lean)** — the `CSSCode` / `LogicalBasis` / `ModMulImpl` / `probability_of_success` definitions the spec consumes.
- **[../Audit/](../Audit)** — the paper audits (Gidney2025, GidneyEkera2021, …) whose capstones are stamped with `#verify_clean`.
