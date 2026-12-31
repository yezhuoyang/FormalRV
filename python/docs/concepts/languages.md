# The four languages

A resource estimate makes many decisions: which circuit, which measurements, which code, which schedule. FormalRV has one
language for each kind of decision, and a compiler from each to the next.

| Layer | Makes explicit | Checked by |
|---|---|---|
| `.prog` | the algorithm, and what it promises | Lean: Hoare logic |
| `.qppm` | Pauli-product measurements, magic states, Pauli frames, noise | Lean: the compiler passes |
| `.qec` | codes, blocks, lattice surgery, decoding | Lean and certificates of the compiler |
| `.sysprog` | time: every operation, link, decoder and factory of a machine | the resource VM |

## One program at every layer

This program measures a qubit and flips it to |0⟩ when the outcome is 1.

::::{tab-set}
:::{tab-item} .prog
```{live}
:hide-code:
:label: One measurement and a gate that depends on it
import formalrv as frv

done = frv.examples.measure_reset.compile(frv.machines.EXAMPLE)
done.prog
```
:::
:::{tab-item} .qppm
```{live}
:hide-code:
:label: The X gate is now a change of the Pauli frame
done.qppm
```
:::
:::{tab-item} .qec
```{live}
:hide-code:
:label: The measurement is now a surgery on a block of the surface code
done.qec
```
:::
:::{tab-item} .sysprog
```{live}
:hide-code:
:label: Every operation has a time and a place
done.sys
```
:::
::::

## What stays

A program keeps its sizes, loops and gadgets through all layers. A `.sysprog` says "repeat this gadget 2,048 times, every
3 µs" and does not list the repetitions. So the programs of whole papers, with billions of operations, are files that a
person can read, and that Lean and the VM can check.

## Where the numbers come from

* The **gates** are counted in Lean, from the source.
* The **qubits and the time** are the verdict of the [resource VM](../reference/vm.md) about the `.sysprog`.
* The **success probability** is a theorem in Lean, from the failure rates that a machine or a paper states.

## See also

[`.prog`](../reference/languages/prog.md) · [`.qppm`](../reference/languages/qppm.md) ·
[`.qec`](../reference/languages/qec.md) · [`.sysprog`](../reference/languages/sysprog.md) ·
[Architecture](../development/architecture.md)
