# Local SSA certificates for varying nested calls

[Examples guide](../README.md) · [Compiler](../../../compiler/README.md) · [VM and syscalls](../../../ftq_vm/README.md)

Saved calculations and test totals describe their recorded fixtures. Re-run the
targeted checks after input changes; they are not a fresh whole-suite verdict.

`QParamSpecSys.CursorSSA` composes historical identity proofs using six independent
namespace cursors. Each child supplies its identity reservation width and a local proof
of uniqueness and containment in that reservation. The next child starts after that
width. A composite child exports the sum of its children's widths and the same local
certificate interface. No caller-wide pairwise disjointness premise is required.

This reuses `WholeTraceSSA`, including factory workspace and record writes. It does not
introduce another lifetime, scheduling, quantum or resource semantics. Identity widths
count names over the whole execution; they do not count simultaneously live qubits.
The resource certificates imported by these examples remain separate obligations.

## General rules and source connection

- `Certificate`, `append`, `Placed.certified` and `Placed.encapsulate` provide the local
  interface and its recursive composition.
- `assemble` constructs successive bases from each child's own width. Its correctness
  theorem quantifies over arbitrary client lists, parameters, widths and starting cursors.
- `localCheck_iff`, `check_sound` and `check_complete` connect the executable local
  checks to those proofs.
- `scheduled` transports historical uniqueness through a complete operation permutation.
  This is SSA preservation only; a permutation must separately satisfy dependency,
  ownership, protocol and machine admission.
- `source_linked` connects the composed proof to the complete canonical `Materialize`
  expansion of the original SysProg body, with calls and loops. It does not replace
  source expansion with a hand-selected instruction list.

`Parametric.lean` uses the complete parsed `probe` gadget from `MixedSystemCalls` and
proves its exact allocation and syndrome histories for arbitrary independent cursors.
`varying_nested_families` then proves SSA for every list of nested batch sizes, including
zero and unequal neighboring sizes. The example `[3, 1, 0, 2]` reserves six ancilla names
and six syndrome names. This theorem is universally quantified, rather than a finite
collection of checked parameter values. Its 5,200 ns probe timing comes from the fixture;
it does **not** prove resource admission for all such families.

`Compile.ExtractionCursorSSA` obtains widths from the explicit scratch and syndrome
bands of the QEC extraction requests. The existing quantum/source coverage check proves
that regrouping contains every operation. Local cursor certificates then prove global
SSA. This adapter supports contiguous source frames; sparse layouts need explicit gap
reservations or the existing general disjoint-frame rule.

## Actual artifacts and independent observations

`Calls.lean` imports the actual flat and nested OCaml outputs and their original QEC
source-link proofs. It checks the chronological execution trace, which can interleave
calls. Identity-based grouping keeps every operation, with permutation coverage proved.
Splitting that trace at an arbitrary instruction count is a checked negative example.

`Extraction.lean` uses the actual FiveQubit and Steane compiler outputs and their existing
source-linked quantum, protocol, resource and SSA certificates. `Factory.lean` uses the
complete hand-authored `MixedSystemCalls` workload, including nested probes and concurrent
caller magic production. All examples have explicit machine and local/program contracts.

| Artifact | Historical ancilla / c / syndrome identities | Live qubit peak | Finish (ns) |
| --- | --- | --- | --- |
| CallProjection/parallel | 3 / 0 / 0 | 8 | 500 |
| CallProjection/serial | 3 / 0 / 0 | 7 | 1,000 |
| CallProjection/nested | 3 / 0 / 0 | 8 | 500 |
| ExtractionSequence/three | 16 / 0 / 16 | 6 | 77,880 |
| ExtractionSequence/traffic | 16 / 0 / 16 | 6 | 55,160 |
| ExtractionSequence/nested-steane | 24 / 0 / 24 | 8 | 96,560 |
| MixedSystemCalls/mixed_two | 10 / 2 / 4 | 6 | 23,800 |

The allocation calls use five persistent data qubits and private widths one and two.
Their opaque preparation reservations require 8 qubits/us in parallel, versus 4 in
series. The first two outputs have identical QEC sources but different machine bandwidths.
The extraction pair changes classical bandwidth from 2 to 3 bits/us, permitting decoding
to overlap later extraction. Steane additionally changes decoder count, gate/reset/route/
measurement/decoder latencies, and routing/ancilla bandwidths. The linked example READMEs
give the hand calculations and the existing machine-capacity rejection controls.

The mixed example has four probe ancillas, two magic outputs and four factory workspace
identities. Only six physical qubits are live at the peak, including two persistent data
qubits. Lean rejects reservation widths that omit factory workspace, one classical record,
or one syndrome record. Released names remain part of the historical frame. A new VM
regression also rejects reusing the first allocation call's retired name in the second,
sequential call, with `SSA_REALLOCATION` at 500 ns.

`VM_AUDIT.json` records all seven independent executions, machines, input hashes and
historical counts. `scripts/vm_audits/audit_cursor_ssa.py` calls the existing independent VM parser,
expander and executor; it does not implement a replacement simulator.

## Validation and remaining boundary

Validation on 2026-09-10: all four example modules and their dependencies built successfully
(3,846 build jobs). All 57 new proof gates across the core, adapter and examples passed
`#verify_clean` with standard Lean axioms only. No `sorry`, custom axiom or `native_decide`
was introduced. The full independent VM suite passed 256 tests, including the machine
parameter, bandwidth, lifetime and protocol controls.

Replay from the repository root:

```text
lake build FormalRV.Examples.CursorSSA.Calls FormalRV.Examples.CursorSSA.Extraction FormalRV.Examples.CursorSSA.Parametric FormalRV.Examples.CursorSSA.Factory
python scripts/vm_audits/audit_cursor_ssa.py FormalRV/Examples/CursorSSA/VM_AUDIT.json
python -m unittest discover -s ftq_vm -p "test_*.py"
```

The local composition mechanism is proved for varying widths and arbitrary nested batch
sizes. It still requires a local certificate for each gadget family. The concrete checks
materialize finite traces; they do not benchmark a 100,000-line proof. General OCaml allocator
refinement, automatic local-certificate synthesis for every lowering branch, arbitrary
quantum callee composition, and complete parameter/address transport remain necessary for
universal QEC-to-SysProg correctness. No compiler behavior changed in this step, and no
new optimality, arbitrary-family resource, or paper resource theorem is claimed.
