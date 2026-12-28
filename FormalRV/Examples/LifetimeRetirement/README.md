# LifetimeRetirement: a released qubit is free, its name is not

[Examples](../README.md) · [Compiler](../../../compiler/README.md) · [Resource VM](../../../ftq_vm/README.md)

After `release_ancilla` the physical qubit can be used again, but the name `ancilla[i]` cannot: every allocation of a
program has its own name. A loop or a repeated call therefore uses few qubits and many names. This folder has no
listing of its own; it collects the listings of other folders that show the rule. For example
`SystemAudit/reuse.sysprog`, with four qubits and eight names:

```
program[data: 0, ancilla: 8, c: 0, syndrome: 0]:
  @0 ns  request_ancilla  count=4  ancilla[0:3]
  @1000 ns  release_ancilla  count=4  ancilla[0:3]
  @1000 ns  request_ancilla  count=4  ancilla[4:7]
  @2000 ns  release_ancilla  count=4  ancilla[4:7]
```

| Listing | Completion (ns) | Peak qubits | Released names |
|---|---:|---:|---:|
| `SplitBinding/split1000` | 7,700 | 5 | 4 |
| `SplitBinding/split2000` | 12,700 | 5 | 4 |
| `SplitBinding/split_serial_decoder` | 14,300 | 5 | 4 |
| `SystemAudit/reuse` | 2,000 | 4 | 8 |
| `SystemAudit/factory` | 6,000 | 4 | 3 |
| `GadgetServices/quantified_nested_fast_prepare` | 2,000 | 2 | 5 |
| `GadgetServices/quantified_nested_gate_limited` | 4,500 | 2 | 5 |
| `GadgetServices/quantified_nested_slow_prepare` | 8,750 | 2 | 5 |

The last three prepare one ancilla per loop trip while a gate runs on the data qubit. A trip takes the longer of the
two: preparation and gate take 400 and 100 ns, 250 and 900 ns, 1,750 and 100 ns. With `n` and `m` trips the program ends
at `epoch + (n + m) * max(preparation, gate)`; the witness is `n=3, m=2, epoch=0`.

## Check this example

```sh
dune runtest --root ftq_vm/ocaml     # from the repository root
lake build FormalRV.QParamSpecSys.SSA.LifetimeRetirement
```

`ftq_vm/ocaml/test/cases/retirement.cases` holds the listings of `SystemAudit` and `GadgetServices`, the latter also at
`(n, m, epoch)` = (0, 2, 37), (3, 2, 101) and (257, 11, 19), and these changes:

| Change | Verdict |
|---|---|
| A new allocation under a released factory workspace name | `SSA_REALLOCATION` |
| The same allocation under a new name | Validated, 7,100 ns, still 4 qubits |
| A gate 1 ns before the preparation of its ancilla ends | `QUBIT_BUSY` |
| A gate on a released ancilla | `USE_AFTER_RELEASE` |

The Python VM, a test oracle, has the same checks in `ftq_vm/test_retirement.py`
(`python3 -m unittest ftq_vm.test_retirement`).

In Lean, [`LifetimeRetirement.lean`](../../QParamSpecSys/SSA/LifetimeRetirement.lean) proves that no later instruction
names a private qubit after its release (`released_private`), for every program with a resource certificate
(`certificate_retired`). An input of a gadget is not private to it, so the theorem does not cover borrowed qubits.
