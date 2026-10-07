# Checked public calls and nested protocol loops

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

Two wrappers each execute a two-iteration protocol loop on disjoint frames. Their saved parallel schedule needs four qubits and 4000 ns; a single decoder serializes them to two qubits and 8000 ns. [Resources](Resources.lean) checks the reservations. [Arguments](Arguments.lean) is generated data; the former separate argument-proof file is absent.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `ArgumentsProof.lean`. Those claims do not provide a current certificate.

Current local source: [Arguments.lean](Arguments.lean), [Resources.lean](Resources.lean). File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Resources.lean](Resources.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.PublicCalls.Resources
python -m unittest ftq_vm.test_public_calls
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

These are actual public-frame/declaration/scheduler outputs from physical gadget ASTs, not
complete QEC compilation examples. The source of the three fixtures is the `--export-nested`
mode of `compiler/test/public_frames.ml`. They extend `PublicFrames` with a wrapper containing
a two-iteration loop. Each iteration calls the seven-instruction preparation/routing/CNOT/
measurement/decoding/release protocol. Two wrappers are called on disjoint frames.

| Machine | Outer call starts (ns) | Completion (ns) | Actual / opaque reserved peak |
|---|---|---|---|
| parallel | 0, 0 | 4000 | 4 / 4 |
| decoder_limited | 0, 4000 | 8000 | 2 / 2 |
| slow_decoder | 0, 0 | 5000 | 4 / 4 |

Each wrapper uses four distinct historical ancilla names but has a peak of two live qubits.
The whole program allocates/releases exactly `{0,1,2,3,10,11,12,13}`. All six call occurrences
return zero ancillas. The root reserves two qubits per wrapper for its complete interval; it
does not add the wrapper reservation to its children's reservations. Decoder slots and all
declared service profiles follow the same call boundary. Single-decoder serialization of the
whole wrappers is intentional encapsulation, not a claim about arbitrary inlined schedules.

`Resources.lean` uses the canonical scheduled certificate command, including source ownership,
completion, SSA and service composition. `ftq_vm/test_public_calls.py` independently checks
the arithmetic, exact names, released-name reuse, nested base loss and wrong arity. Lowering
decoder or bandwidth capacities is refused. Raising only the wrapper's declared classical
bandwidth above its children's actual demand is also charged and refused: local proof
encapsulation does not permit the caller to ignore the wrapper's authored profile.

## Compiler fix and local proof

Before the fix, `gadget_body_for_export` silently accepted short/long extraction-helper calls,
wrong reserved helper signatures, duplicate callee declarations, duplicate formals, and unknown
ordinary callees when the caller had no frame. All six regression controls now refuse these
cases. Reordered ordinary formals and both fixed extraction-helper conventions retain their
expected offsets. With a complete declaration table, each call must resolve uniquely. Standalone
gate-level inspection may omit the table only for the two known extraction helpers, whose
canonical three-argument signature is still checked.

[PublicCall.lean](../../Compile/Lowering/Calls/PublicCall.lean) proves checked rebasing with shared normalized simultaneous substitution.
It preserves arity and formal uniqueness and establishes evaluation for arbitrary callee scalar
expressions. The original argument and its frame offset are both evaluated in the caller.
`Arguments.lean` is generated from four actual compiler input/output argument lists, including
the loop's call shape, reordered generic arguments, and both extraction helpers.
`ArgumentsProof.lean` checks these exact exports and proves their meaning for every caller
valuation. A formal name appearing inside an actual argument is not accidentally rebound early.

The public-frame historical SSA lemmas now reuse `CompositionalSSA.transported_histories`,
removing a duplicate induction while preserving their public theorem signatures.

This is not universal correctness of the OCaml traversal. General internal namespace merging,
arbitrary nested binder transport, source quantum semantics for all QEC lowering branches, and
guarded resource admission remain separate obligations. These fixtures certify upper bounds;
they do not establish tight all-schedules lower bounds.

## Reproduction

From `compiler`, run:

```sh
dune exec test/public_frames.exe -- --export-nested ../FormalRV/Examples/PublicCalls ../FormalRV/Examples/PhysicalRanges/fast.sysprog
dune exec test/public_calls.exe -- --export ../FormalRV/Examples/PublicCalls
```

From the repository root, run:

```sh
lake build  FormalRV.Examples.PublicCalls.Resources
python -m unittest ftq_vm.test_public_calls
python scripts/vm_audits/audit_public_calls.py FormalRV/Examples/PublicCalls/VM_AUDIT.json
```

The compiler suite passed in the isolated `_build_public_frames` directory. Logs under
`compiler/_scratch/resource-review/public-calls-*` record the six failing baseline controls,
passing fixed controls, Lean certificates, and the 318-test VM suite. No universal compiler
correctness conclusion is inferred from those finite regressions.

</details>
