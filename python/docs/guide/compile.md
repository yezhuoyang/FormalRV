# Compile

`prog.compile(machine)` takes a program through all four layers and lets the resource VM replay the result.

```{live}
:label: Every pass, what it changed, and the verdict
import dataclasses

import formalrv as frv
from formalrv import machines

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def pair():
    prog.wires(q=2)
    prog.h(0)
    prog.cx(0, 1)


done = prog.compile(machines.EXAMPLE)
done
```

## The verdict

```{live}
print(done)
```

| Attribute | |
|---|---|
| `done.verdict.valid` | whether the VM accepted the schedule |
| `done.verdict.qubits` | the largest number of physical qubits in use at one time |
| `done.verdict.seconds` | the time of one run |
| `done.verdict.report` | everything the VM reports |
| `done.prog`, `done.qppm`, `done.qec`, `done.sys` | the program at each layer |

The numbers are upper bounds: this program, compiled in this way, fits this machine with so many qubits and so much time.
They are no claim that the algorithm needs that much. The verdict says nothing about errors; for that, see
[Noise](noise.md).

## Machines

`machines.EXAMPLE` is a small machine:

```{live}
print(machines.EXAMPLE)
```

Change a field and compile again to see what limits a program:

```{live}
bigger = dataclasses.replace(
    machines.EXAMPLE, qubits=20_000, decoders=10, qubit_routing_bandwidth=32
)
prog.compile(bigger).verdict
```

[Machine specification](../reference/machine.md) explains every field.

## Codes and sizes

`prog.code(frv.surface(d=5))` chooses the surface code and its distance. The compiler does not choose a distance for you.
`machines.EXAMPLE` is for distance 3, blocks of nine qubits. `machines.example(25)` is the same machine for distance 5:
its qubits and its data rates grow with the block.
A program with a size needs its value: `prog.compile(machine, point={n: 4})`. Without a machine, the compile stops at the
`.qec`.

A line `note:` in the printed result says what the program may not have meant: a record that is read before it is written,
or a size that has a value and is not used. The distance, for example, belongs to the code and is not a size.

## When it is refused

`CompileError` has the message of the stage that refused. Its `compilation` holds the layers up to there, and draws them.

```{live}
try:
    prog.compile(machines.NARROW_LINK)
except frv.CompileError as refused:
    print(refused)
```

"Found by …, a check that the compiler makes of its own listing" means that the compiler could not follow the sizes of
the program, or that it is wrong. Write the program for one size, with Python loops. If that is refused too, please
[report it](https://github.com/yezhuoyang/FormalRV/issues) with the program.

## See also

[Read a compile step by step](rewriting.md) · [Check a compile](check.md) · [The four languages](../concepts/languages.md) ·
[The compiler](../reference/compiler.md) · [The resource VM](../reference/vm.md)
