# Per-call symbolic specifications through nested callers

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`fast.sysprog` and `slow.sysprog` are small hand-authored system programs. The global witness
sets `n=0`, but two simultaneous `outer` calls receive `n=1` and `n=3`. Each outer loop invokes
`pulse(q,i+1)`, whose own loop, duration, and reserved gate count use that local argument.
The caller measures the first qubit after its call returns, then decodes the record while
the second outer call is still running. Every machine value has an explicit unit.

| Printed machine | Gate | Measurement | Decoder | Classical capacity | Written time interval | Qubits |
|---|---:|---:|---:|---:|---:|---:|
| fast | 100 ns | 300 ns | 2,000 ns | 32 bits/us | 2,000–2,400 ns | exactly 2 |
| slow | 250 ns | 800 ns | 7,000 ns | 2 bits/us | 7,000–8,050 ns | exactly 2 |

The concrete upper bound is gate + measurement + decoder latency. The lower bound is a
mandatory decoder-duration floor. It is intentionally weaker than the Python VM's 2,300/7,800 ns causal
floors; neither bound claims scheduling optimality. Both bounds are written in each file.

The program has nine primitive operations and six dynamic calls. Its caller retains only two
opaque outer-call items plus measurement and decoder items. The outer calls reserve one and
three gate slots, even though their physical bodies use at most two simultaneously.
Descendant reservations are checked against each parent and are not added again at the caller.

The cases of `ftq_vm/ocaml/test/cases/parametric_call_scopes.cases` vary local counts through 32
and exercise all six reservation capacities. The resource VM refuses a smaller parent profile
(`GADGET_PROFILE_NOT_ADMITTED`), an undersized local runtime (`GADGET_BUDGET`), and leaking the
caller's `i` into a callee clause (`UNBOUND_PARAMETER`). It validates the listing in which two
calls overlap on the same data qubit and counts nothing for it in `protocol_findings`;
whole-call ownership is a rule of the Python VM (`CALL_OWNERSHIP`), one of those listed in
`docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md`. Classical reservation cases
explicitly add a 3 bits/us call reservation to 4 bits/us measurement traffic: capacity
6 fails and 7 passes. Other service-axis variants test declared reservations; they do not
claim to execute factory, routing or ancilla instructions in this particular example.

Run `python3 -m ftq_vm run-sysprog FormalRV/Examples/ParametricCallScopes/fast.sysprog --json`
or `dune runtest --root ftq_vm/ocaml` from the repository root.

Limits: these are system-level examples, not QEC compiler correctness proofs.
It does not infer universally quantified contracts or an optimal schedule. Quantum correctness
of reordering, general protocol-proof synthesis, continuous idle protection, and the complete
paper proofs remain separate work. Optional pending-syndrome metadata is retained but not
discharged by these resource rules.

## Check this example

No Lean module checks the files of this folder. From the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
