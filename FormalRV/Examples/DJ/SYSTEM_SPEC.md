# DJ physical resource status

[Complete algorithm walkthrough](README.md) · [VM and syscalls](../../../ftq_vm/README.md)

The saved [DJ.sysprog](DJ.sysprog) contains a physical listing, a machine block
and a factory contract. It currently has **no program or gadget resource
contracts and no parameter witness**. It is not an admitted whole-program
resource result. This status concerns the physical stage; the walkthrough
separately derives the algorithm's semantics and source-level costs.

## Saved machine assumptions

[DJ.machine](DJ.machine) agrees with the machine block in the saved listing:

| Capacity | Value |
|---|---:|
| Physical qubits | 9,739 |
| Factories / gate slots / decoders | 1 / 1 / 5 |
| Classical bandwidth | 64 bits/µs |
| Routing / preparation bandwidth | 16 / 64 qubits/µs |

| Operation | Duration (ns) |
|---|---:|
| One-qubit / two-qubit gate | 25 / 50 |
| Measurement / reset | 550 / 250 |
| Route / decode | 1,000 / 10,000 |
| Magic request / frame update | 135,000 / 25 |

The factory contract declares 9 output qubits, 819 workspace qubits and
135,000 ns latency. Its internal reservations are one gate slot, one decoder,
8 bits/µs of classical traffic and 2 qubits/µs of routing. These are explicit
test assumptions, not a proof of factory implementation or fidelity.

## Missing physical obligations

The listing retains the parameters `theta`, `phaseNum`, `phaseDen`, `n` and `a`.
Its program has `9*n + 9` resident data qubits and symbolic ancillary and record
register widths. There are fourteen gadget definitions, but the only named
specification is `spec factory`.

[SystemSpec.lean](SystemSpec.lean) was written against an earlier declaration set:
it expects program/gadget budgets and a witness including `n=2, a=1` that are
absent from the current saved listing. Its old surface-round certificate and
one-second program target must not be reported as a fresh certificate for these
bytes. A 15,700 ns span printed on a round is not by itself a resource proof.

From the repository root, these commands expose the missing contracts:

```sh
python -X utf8 scripts/artifact_checks/check_sysprog_specs.py --root FormalRV/Examples/DJ
python -m ftq_vm.sysprog FormalRV/Examples/DJ/DJ.sysprog --json
```

**Expected: rejection.** The first command checks this folder's current and
legacy listings and reports missing budgets/service profiles. The detailed VM
rejects the current listing with `missing required declarations: spec program`.
A passing parse of instructions, a machine capacity, or a declared factory
contract does not establish the missing whole-program obligations.

For complete small examples with independently checked physical schedules,
continue with [system calls](../SystemAudit/README.md) and
[scheduling](../SystemScheduling/README.md). The DJ listing needs valid contracts,
a concrete parameter point and successful resource/protocol checks before it
can support a physical resource result.
