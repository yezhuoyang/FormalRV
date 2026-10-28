# Returned syndrome timing at an opaque call boundary

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

The scheduler now infers measurement-output identities and readiness offsets during its
existing local gadget analysis. A nested parent consumes the child's summary. The caller's
response check reads that summary and keeps the named call intact. It does not reopen the
callee to reconstruct measurement/decoder pairs.

No Lean module checks the files of this folder.

No new textual spec syntax is
introduced: machine, gadget and program resource clauses retain QParamSys/QParamSpecSys syntax.

## Hand calculations and independent checks

`sample(q, slot)` measures one borrowed qubit into one syndrome record. `wrapped` calls it at
500 ns. Two disjoint wrapper calls may overlap. With two decoders, both decode jobs start at
the wrapper's completion and take 2,000 ns.

| Measurement | Decoders | Serial source | Scheduled completion | Peak | Written lower bound |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1,000 ns | 2 | 7,000 ns | 3,500 ns | 2 qubits | 3,000 ns |
| 1,700 ns | 2 | 8,400 ns | 4,200 ns | 2 qubits | 3,700 ns |
| 1,000 ns | 1 | 7,000 ns | 5,500 ns | 2 qubits | 5,000 ns |

The written upper budgets remain the source's valid, looser budgets. The lower claims use
measurement plus unavoidable decoder service. They do not use the wrapper's 500 ns padding,
so they remain weaker than the concrete schedules. These new text files have independent VM
checks.

With one decoder, issuing both measurements immediately gives a resource-admitted 5,500 ns
candidate, but one syndrome waits 4,000 ns instead of the source's 2,000 ns. The additional
response audit rejects it. The optimizer now pairs each closed producer call with its decoder
and delays the second call to 2,000 ns. It still completes at 5,500 ns, with both responses
limited to 2,000 ns. The call keeps its full authored reservation; no internal idle gap is exposed.
Pairing currently excludes gadgets that allocate private qubits or transfer returned qubits.

## Run the audit

Run from the repository root:

```sh
dune runtest --root ftq_vm/ocaml
```

The cases of this folder's seven listings are
[`decoder_ports.cases`](../../../ftq_vm/ocaml/test/cases/decoder_ports.cases). The resource VM
validates the source and checked listings at the completions of the table above and 2 qubits.
It refuses reduced decoder capacity, classical bandwidth and qubit capacity, borrowed-qubit
overlap, and an early decode. It validates `queued_unsafe` at 5,500 ns; the response bound is
the separate check described above.

Conditional outputs, imported syndrome inputs, and arbitrary parametric caller analysis still
need interfaces. The new compiler inference rejects these instead of assuming ready records.
Full paper resource certificates remain 0/3. The main paper path is hierarchical contracts and
symbolic loop composition, not replay of the large GE2021 reference trace.

## Check this example

Run the [VM regression](../../../ftq_vm/test_decoder_ports.py) from the repository root:

```sh
python3 -m unittest ftq_vm.test_decoder_ports
```

Use the parameters and machine declared by this example. Negative controls are
expected to be refused; a passing component check is not a full-paper resource result.
