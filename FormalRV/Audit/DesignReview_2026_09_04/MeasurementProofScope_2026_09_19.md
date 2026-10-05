# Measurement proof coverage

**Current result:** both authored measurement rows are individually certified after
the in-place repair, full aggregate, fresh canonical source pins and post-build census.
The certified three-paper lower bound is now ten; the exact total is still unknown.


## Measured-row scope review and repairs, 2026-09-19

The old GE exponent-measurement proof ties cb to measurementBase(v), the parent's
ctrl+1+measLaChain address. CainXu's transport inherits that restriction. The actual
authored gadget guards permit other disjoint addresses, including zero. Passing
the old SemanticAt theorem therefore does not certify every authored instance.
This is a proof-coverage omission, not a paper bug or a circuit/spec transcription bug.

The checked development draft generalized the universal Hoare support, full semantic
outcome and actual literal-call lowering with cb as a free physical argument. Its
parallel module layout is superseded: integration generalizes the existing
`HoareExpMeasureRow`, `HoareExpMeasureDischarge` and CainXu
`HoareExpMeasureTransport` modules in place. There is one implementation proof;
parent-specific callers keep their old address as a default argument.
They use the maintained emLower/emCellCom semantics and emLoop_word_contract, decode
every geometric condition from the existing source guard, and construct record origin
zero in the literal-call context. Both probability-one bounds are unchanged.
No source premise, .prog, .qppm, circuit body or success bound was changed.

The review also checks the current complete GE readout and Gidney gQftStage claims,
with explicit absolute-context wrappers and call-free parsed bodies. These two
existing implementations do not carry the parent-specific cb restriction.

The combined four-module check passes 32 clean and nine dependency gates. All 1034
copied import artifacts, the archived 1540-source aggregate and three metadata files
were rehashed. Normal-module integration, fresh bindings/census and strict recording
are pending. The certified minimum remains eight; these four are closure candidates,
not four new certifications yet. No whole-paper proof is complete.

Evidence: `tmp/measurement-closure-checked/validation.json`.

## Integration discipline

The old standalone draft modules and their failed/successful check logs remain
historical evidence only. They will not be imported or installed. New literal-call
bindings live in the existing discharge/transport modules and reuse their generalized
row theorems. No theorem is re-proved by a replacement interpreter. The census
improvement is in the existing `scripts/surveys/SurveyImplementationCensus.lean`, not a
second maintained census. Normal aggregate integration and post-build census are
required before any additional closure certificate is recorded.

## In-place aggregate result

The existing three modules pass their targeted check: 51 clean, eight dependency
and two contract-use checks. The full staged aggregate then passed 4955 jobs,
6680 clean, 830 dependency and 187 use checks, with zero missing gates. All 1546
inputs and three metadata files were rehashed unchanged. Existing parent consumers
and both GE/CainXu final semantic endpoints compiled with the generalized default
address interface. Post-build census is running; strict accounting stays at eight
pending the remaining integration/certification steps. The staged swap source
changes remain uninstalled in the shared tree.

Evidence: `tmp/inplace-measurement-scope/targeted-validation.json` and
`tmp/inplace-measurement-scope/aggregate/validation.json`.

The final review freshly parses both current shared-tree `.prog` files and proves
that the gadget environments, definition environments and reviewed measurement
SpecBlocks equal the inputs of the built proofs. Thus the two leaf certificates
apply to the current canonical sources even though unrelated stronger swap specs
are still staged. All 1540 canonical inputs and the separate 1546 staged inputs
were rehashed. The fresh census checks 32429 theorems and 332 reflected bindings.
The new certificates are in `tmp/inplace-measurement-scope/strict-certifications.json`.
