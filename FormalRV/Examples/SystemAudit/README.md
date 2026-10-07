# Hand-calculated system examples

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

These artificial programs have hand-calculated resource expectations. The factory fixture, for example, peaks at four qubits and finishes at 6000 ns; its weaker two-qubit / 5000 ns lower bounds are separate claims. [Proofs](Proofs.lean) is the current instance source.

## Current evidence boundary

The earlier checkpoint below names proof files that are no longer present: `LowerBoundScopeControls.lean`. Those claims do not provide a current certificate.

Current local source: [Proofs.lean](Proofs.lean). File presence is an inventory check, not a fresh proof build.

## Check this example

The local [Proofs.lean](Proofs.lean) states the checked obligations. From the repository root:

```sh
lake build FormalRV.Examples.SystemAudit.Proofs
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.

<details>
<summary>Earlier design notes and hand calculations</summary>

These checkpoint notes include retired modules and superseded status claims.
Use the current source inventory and checks above for present evidence.

Each `.sysprog` includes an explicit-unit machine, factory contract, program budget, and specs for
every declared gadget. All numbers are artificial physical test parameters. `expected.json` contains
independent hand calculations; `Proofs.lean` reads these exact files through QParamSys/QParamSpecSys.
Regenerate the authored text with `python -m ftq_vm.small_cases` from the repository root.

See [BOUND_SEMANTICS.md](BOUND_SEMANTICS.md) for the distinction between concrete upper schedules
and universal CFG lower bounds. `LowerBoundScopeControls.lean` checks a counterexample to treating
the legacy macro-task projection as a universal source-execution lower bound.

| Example | Exact peak qubits | Completion ns | Proven qubit floor | Proven time floor ns |
|---|---:|---:|---:|---:|
| gates_decode_frame | 2 | 3650 | 2 | 2000 |
| prepare_release | 3 | 1100 | 3 | 1000 |
| reuse | 4 | 2000 | 4 | 1000 |
| overlap_preparation | 7 | 1500 | 4 | 1000 |
| factory | 4 | 6000 | 2 | 5000 |
| parallel_factories | 6 | 6000 | 2 | 5000 |
| parallel_decoders | 2 | 2300 | 2 | 2000 |
| parallel_routes | 4 | 1200 | 4 | 1000 |
| nested_calls | 1 | 400 | 1 | 200 |
| parallel_calls | 2 | 100 | 2 | 100 |
| time_units | 1 | 1300 | 1 | 150 |
| empty_loop | 1 | 0 | 1 | 0 |
| private_calls | 2 | 2200 | 2 | 1000 |
| parallel_private_calls | 4 | 1100 | 2 | 1000 |

The lower bounds quantify over every independently admitted retiming preserving the instruction
multiset and input data width. They need not be tight, and do not assert that qubit and time minima
are simultaneously achievable. The factory floor shown here is only the largest workspace batch;
it does not yet add the simultaneously retained output/data to that floor. Upper bounds concern
the concrete printed execution and include those qubits.

Coverage includes all eight primitive durations, all seven physical/service capacities, concurrent
requests, prepared-but-not-yet-released storage, workspace and output release, physical storage reuse,
half-open boundaries, nonzero/nested/empty loops, disjoint overlapping calls, and private gadget
allocation. Mutation tests in `ftq_vm/test_sysprog.py` exercise malformed specs, undersupplied
machines, invalid routes/records, premature use, leaks, bad call spans, and ownership violations.

Run `python -m ftq_vm.audit --lean --report audit.json` for hand/VM/kernel comparison.
See `ftq_vm/TEXT_SYSPROG.md` for the precise supported language and the remaining compositional
gadget proof obligations. These examples prove physical resource admission, not quantum semantics.

Released virtual allocation identities remain retired. The `reuse` example names eight distinct
ancillas in two batches while using only four physical slots at once. Both the text VM and the
canonical Lean certificate now check this historical SSA condition, including factory workspace.

</details>
