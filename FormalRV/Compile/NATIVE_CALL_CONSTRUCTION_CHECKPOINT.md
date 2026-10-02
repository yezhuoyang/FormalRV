# Native call construction — 2026-09-19

This discharges the call entry/return sub-obligation of **R3**, not the whole-plan induction.
The withdrawn 96% estimate is not reinstated. No OCaml production code changed in this step.

## Removed premises

`NativeResourceCalls.resolved` derives the independent target interpreter's call resolution
from `NativePlanCalls.localCheck`. It reads the checked argument arity, actual callee formals,
family identifiers and hidden argument positions. Numerically equivalent hidden base
expressions are supported through `equalIndex_eval`; syntactic equality with the cursor is
not assumed. User actuals and all five base arguments are evaluated in the caller before
installing the callee bindings.

`NativeResourceCalls.call` constructs decoding and allocation together. The width-independence
and return-cursor premises come from the same native admission result. Its recursive inputs
are the actual callee-body certificate in the derived context and the continuation certificate.
The caller no longer supplies a separate successful call-resolution proof or call window.

Source/target shape decompositions and lookup results are still explicit, checkable inputs,
as are the enclosing family invariant and active recursive-rank condition. Ordinary calls
have no rank condition to discharge. Deriving active self-call reachability and all callee
induction hypotheses from the complete accepted plan remains in the general induction.
The theorem does not by itself equate source arguments with emitted arguments: that is the
existing source-coverage pass's responsibility. No checker or theorem contract was weakened.

## Existing artifacts now use the result

- `ResourceComposition.Calls.emitted_resources` uses the new constructor for the actual
  emitted ordinary helper call, with arbitrary environments, incoming frames and call fuel.
- `ResourceComposition.RecursiveFile.recursive_resolved` uses native admission for the actual
  retained self-call. Its existing whole-file theorem for every natural recursion depth,
  resource capacities and underallocation controls continues to pass.

Existing public theorem statements are preserved. These examples remain in the root imports
and the normal/direct release lists; no extra fixture or alternate resource semantics was added.

## Validation

- `m5-native-call-direct-final.log`: all four generic clean gates pass.
- `m5-native-call-example-direct.log`: all six helper-call clean gates pass.
- `m5-native-call-integration-final.log`: successful normal build (3,979 jobs), including
  the generic constructor, helper fragment, all-depth recursive certificate and controls.
- `m5-native-call-artifact-fresh.log`: fresh direct Lean check of the original source/QEC
  artifact succeeds, including source/target freshness and all native plan gates.
- `m5-native-call-helper-export.log`: fresh native `export_plan` generation succeeds.
  QEC bytes and the complete exported proof match the registered `Recursive` artifacts
  after the usual output-path substitution. Earlier proof drafts are superseded by the
  successful logs above. Logs reside in `compiler/_scratch`.

The generic `qec` command was first tried without a machine and correctly refused because
that command also runs R2. Freshness was then checked with the existing R1 native plan exporter,
the same path used by the release script for this fixture. No machine assumption was invented.
This is not a full native suite or system release rerun; production code was unchanged.

Next: compose these checked call boundaries and the existing loop constructor in the plan
induction, including nested relocation and recursive reachability. Source loop normalization,
the remaining source/service resource joins, and the full release gate remain separate exits.
