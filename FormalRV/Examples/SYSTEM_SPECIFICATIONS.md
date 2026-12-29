# Machines and resource contracts of the examples

[Examples](README.md) · [Machine format](../../MachineSpectable.md) · [Resource VM](../../ftq_vm/README.md) ·
[QParamSpecSys](../QParamSpecSys/README.md)

A physical listing depends on the program, on its code and on a machine. Every `.sysprog` example therefore states a
machine, and most state budgets for the program and for each gadget. This page says where these inputs are, what their
numbers mean, and what a check of them shows. The fields and units are described in
[MachineSpectable.md](../../MachineSpectable.md).

## The inputs of a compile

| File beside the program | Content | Option of the compiler |
|---|---|---|
| `NAME.machine` | Capacities, durations and the factory contract | `--machine FILE`, required |
| `NAME.sysspec` | One `spec` block per gadget and one for `program` | `--system-spec FILE`, or `--opt derive-contracts`, which prints contracts that the compiler derives |

An incomplete machine is refused and no default is filled in. A schedule belongs to its machine: changing the machine
block of a listing does not reschedule it, so compile again instead. The four commands from a `.prog` file to a checked
listing are in the [compiler guide](../../compiler/README.md#compile-a-small-example), on the example
[MeasureReset](MeasureReset/README.md).

## What the numbers mean

The machines are small test profiles, chosen so that the examples can be followed by hand. Unless an example says
otherwise they are assumptions, not measurements, and not values from a paper. The same holds for factory contracts
such as 819 workspace qubits and nine output qubits.

A budget is a claim that a checker can accept or refuse:

```
spec program:
  resource { qubits: 9739 total, runtime: 1000000000 ns }
```

`qubits` bounds the physical qubits in use at any time, with data, ancillas and factory workspace. `runtime` bounds the
completion time from time 0, with latencies and waiting. Printing a budget proves nothing. A listing without
contracts, such as [DJ](DJ/SYSTEM_SPEC.md), is not an admitted resource result.

`Cuccaro`, `Gidney`, `ModMult` and `Primer` are gadget libraries without a main program. Their generated program is
`skip` and is labelled so. A bound on it says nothing about the gadgets, so prove resources for a program that calls them
([Cuccaro](Cuccaro/README.md)).

## Checks

| Check | Command | What it shows |
|---|---|---|
| Declarations | `lake env lean --run scripts/lean_checks/CheckExampleSysSpecs.lean` | The Lean readers accept the machine and contract blocks of the listings with a numeric budget; the others are listed by name |
| One listing | `ftq_vm/ocaml/_build/default/resource_vm.exe FILE.sysprog` | The printed schedule fits its machine and its budgets |
| In Lean | `sys_certify_resources from "FILE.sysprog"` ([QParamSpecSys](../QParamSpecSys/README.md)) | The same for a finite listing, as a theorem |

None of them shows that the program computes the right result, or that a factory contract can be met.
