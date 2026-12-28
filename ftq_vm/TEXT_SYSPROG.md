# The comparison VM

[VM overview](README.md) · [The resource VM](SYMBOLIC_OCAML.md) ·
[Lean certificates](../FormalRV/QParamSpecSys/README.md) · [Machine fields](../MachineSpectable.md)

`sysprog.py` is a second, independent interpreter of `.sysprog` listings, used to test the resource VM on
small programs. It writes out every loop and call and simulates the result operation by operation. It is not
the evaluator of record: its `PASS` is a comparison and never an admission. No rule is added to it, and
it is retired when every rule that only it checks has an OCaml counterpart
([the rules and where they stand](../docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md)). It imports no
compiler, Lean or resource VM code, and needs only Python's standard library.

```sh
python3 -m ftq_vm run-sysprog FormalRV/Examples/SystemAudit/factory.sysprog
```

```
PASS FormalRV/Examples/SystemAudit/factory.sysprog: final_time=6000 ns, peak_qubits=4, reserved_peak_qubits=4, operations=5
```

The exit status is 0 for a pass, 1 for a refusal and 2 when the run could not be made. A refusal has a stable code,
the source line, the time and the call stack. `--json` prints the full result, and `--max-ops` (default 1,000,000)
bounds the expansion.

## Machine, time, and bandwidth

Every machine field carries its unit, and the eight durations must be positive
([field list](../MachineSpectable.md)). A timing header in the listing must agree with the machine.

Execution windows are half-open: an operation that ends at `t` frees its service for one that starts at `t`. An
explicit release at the same time comes first when it is listed first.

A request for `N` ancillas occupies `ceil(1000*N/reset_ns)` qubits/µs for the whole preparation. Routing and
record traffic are reserved in the same way over their own durations. Rates round up, and bursts inside a reserved
interval are not modelled. A release costs no time. Factory workspace is charged over its production interval, and
the gates, decoders and traffic inside a factory add to the printed ones.

A decode with an input time, `c[7:9] -> decode_syndrome rounds=27 input_ns=1500 ns`, lasts the input time plus
`decoder_latency_ns`. It holds one decoder and the rate `ceil(1000*N/input_ns)` for the whole job, and the
result is decoded at its end. Without `input_ns` the decode lasts `decoder_latency_ns`.

## Runtime checks

- **Storage.** Initial data, every allocation and factory workspace are counted in one ledger. A released name is
  never allocated again (`SSA_REALLOCATION`). At the end no ancilla and no workspace may be live.
- **Qubits.** An operation holds its qubits exclusively, after their preparation has completed (`QUBIT_BUSY`). A
  two-qubit gate needs a completed route (`ROUTE_REQUIRED`).
- **Records.** A measurement must write a record, a decode needs completed records, and frame updates and parities need
  decoded values. No syndrome may be left undecoded (`PENDING_SYNDROME`), and no record is written twice
  (`RECORD_OVERWRITE`).
- **Services.** The six service axes are swept over all reservations in time order (`SERVICE_CAPACITY`).
- **Budgets.** The program and every called gadget need budgets for qubits and runtime, and a called gadget needs all
  six services (`GADGET_PROFILE`).

**Calls.** A call holds its whole footprint of borrowed qubits for its declared span, idle gaps included, and its
private storage at its peak for the same span. The caller may not use them during the call. Private allocations
must be released, or handed over and declared with `returned_ancilla_qubits`. The callee may not release a
borrowed qubit. A gadget may call itself when one argument, always the same one, strictly decreases. Mutual recursion
and more than 256 active calls are refused.

The result therefore has two times and two peaks:

| Field | Meaning |
|---|---|
| `final_time_ns`, `peak_qubits` | The last operation's end, and the peak of the physical allocation ledger |
| `reserved_until_ns`, `reserved_peak_qubits` | The end of the last call's span, and the peak with each call's private storage held for its whole span |

Admission uses the reserved peak, so a program can be refused although its physical peak fits. The hand-calculated
listings of [CallMemory](../FormalRV/Examples/CallMemory/README.md) show both.

## What it does not run

Guards on measured records, `case`, open tables, `idle_extract` and `ppm_rotate` are refused rather than given a cost
of zero. A lower-bound claim is accepted only with evidence that does not depend on the schedule: a mandatory
latency, a measure and decode dependency, or a service's total work.

Three small audits cover guards on their own:

| Command | What it checks |
|---|---|
| `python3 -m ftq_vm.guard_paths PATH.sysprog` | Runs the interpreter on every combination of guard outcomes, at most `--max-paths` (256) |
| `python3 -m ftq_vm.guard_dependencies PATH.sysprog` | Every guard is preceded by its selector, and its body starts after the selector completes |
| `python3 -m ftq_vm.potential_ssa PATH.sysprog` | No allocation or record name is used twice, over all guard bodies and without enumerating outcomes |

The last one admits no resources: it reports `ssa_checked: true` and `resource_admitted: false`.

## What a pass means

The interpreter simulates resources and protocol order. It does not simulate quantum states, and it shows neither the
correctness of a code or a surgery nor an error rate. Agreement with the resource VM is evidence that both follow the
rules, not a proof that either does. The Lean certificates over the same listings are separate, and no output of
either VM is a premise of them.
