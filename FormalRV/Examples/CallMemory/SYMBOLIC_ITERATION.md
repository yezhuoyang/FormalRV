# Symbolic resource certificate checkpoint

This step closes expanded service-check evaluation for a sequential indexed gadget family.
It reuses the existing materializer, execution interpreters, service weights, and final program
resource certificate. It introduces no substitute resource semantics or trusted simulation result.

## Reusable rules

`QParamSpecSys/IterationResources.lean` connects `ExecutionIterations.iterations` to the canonical
`VerifiedResources.Certificate`. Each indexed invocation supplies its execution proof and exact
returned memory/protocol state. Its `GadgetServices.CertifiedGroup` supplies all six service axes.
The caller proves ordered, nonoverlapping reservations and per-axis capacity bounds. The rule
derives the global service check through `machine_check_of_reservations`; it does not evaluate
the expanded check. Factory contracts, supported instructions, positive durations, qubit capacity,
final release and protocol completion remain explicit obligations. Zero iterations are included.

`QParamSpecSys/MaterializeLoopComposition.lean` connects one universally quantified per-trip
expansion equation to the executable loop materializer. Fuel bounds syntax/call nesting and is
independent of the number of trips. This rule retains exact operation multiplicities and refuses
to replace an omitted or failed child with an empty trace.

These rules accept previously proved nested bodies. They do not automatically synthesize a
callee invariant, prove quantum correctness, or infer source-call ownership. Concurrent calls
continue to use the existing parallel composition and full-footprint reservation rules.

## Actual source family

`symbolic_prepare.sysprog` declares a one-qubit machine with ancilla bandwidth 1 qubit/us,
preparation latency 1000 ns, and one-qubit gate latency 100 ns. A gadget requests one ancilla,
applies H after preparation, and releases it at 1100 ns. Trip `i` uses ancilla address `i` and
starts at `1100*i`. The program declares ancilla namespace width `n`; this is not `n` live qubits.
Every gadget profile and the program budget have explicit units.

`SymbolicPrepare.lean` reads this text and proves:

- Exact source materialization for every natural `n`, with fixed fuel 7.
- A canonical resource certificate, final empty live ledger, and physical peak `min n 1`.
- Exact completion `1100*n` ns, including the final release; source-call returns obey the same bound.
- The named gadget service profile and the named gadget runtime budget.
- The existing whole-file `ProgramResourceBounds.Certificate` for every `n <= 100000`, binding
  the parsed source, parameter witness, widths, machine/header agreement, and authored budget.
- For every independently admitted retiming preserving instructions, time is at least `1000*n`
  ns, from ancilla preparation work. For `n > 0`, at least one qubit is required. The time floor
  does not claim the concrete schedule is optimal.

`SymbolicPrepareScale.lean` specializes the same file theorem at 1 and 100000 calls. Each
specialization measured 9 elaboration heartbeats. It also proves distinct loop iterations have
disjoint complete ancilla footprints. The large specialization does not execute a 300000-step
interpreter in Lean. The one-time generic proof and import/build costs are separate measurements.

## Independent audit

`ftq_vm/test_symbolic_prepare.py` checks 0, 1, 2, 3, 10 and 1000 calls against hand calculations,
plus mutations for missing release, early use, inadequate ancilla bandwidth, overlapping calls,
and an insufficient program time budget.

`compiler/_scratch/resource-review/SYMBOLIC_PREPARE_BENCHMARK.json` records an independent VM
execution at witness `n=100000`: 100000 calls, 300000 instructions, one live/reserved qubit,
110000000 ns completion, and ancilla bandwidth peak 1 qubit/us. Source and interpreter hashes
are recorded. The final run took 76.61 seconds in the shared checkout.

The final proof/regression report is `SYMBOLIC_ITERATION_AUDIT.json` in the same scratch directory.
It reports PASS without source drift: 33 clean declarations across four fresh proof roots,
160 Python tests, 22 VM cases, and 12 byte-identical reproduced compiler artifacts.
`SYMBOLIC_ITERATION_VALIDATION.json` additionally confirms current source and benchmark interpreter
hashes and the two 9-heartbeat specialization measurements. The earlier failed footprint-proof
attempt remains in `symbolic-iteration-audit-failed-scale.log`; it is not the passing checkpoint.
Fresh elaboration of the generic example took 44.47 seconds; the specialization module took
34.96 seconds including imports and proof-gate checks. The 9-heartbeat figures measure the
individual theorem-specialization commands, not total process startup or import time.
The new `--proof-file` audit option
permits focused fresh elaboration while retaining compiler artifact reproduction, both Python
test suites, VM fixtures, import-dependency builds, and source-hash drift detection.

## Remaining work

The indexed family is currently authored in Lean. The OCaml compiler still needs to emit and bind
such reusable certificate families for general QEC gadgets, mixed classical interfaces, and
nested loops. Universal QEC semantic/SSA refinement, unresolved table/guard/recursive-call cases,
and remaining maintenance scheduling optimization are not established by this checkpoint.
The three paper resource theorems are not claimed here.
