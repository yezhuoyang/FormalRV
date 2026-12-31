# A T gate at every layer

A T gate is not in the surface code's own set of operations. This page follows one T gate down through the four languages.

::::{tab-set}
:::{tab-item} 1. The program
The gate is a rotation by π/8 about Z.

```{live}
:label: .prog
import formalrv as frv

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def t_gate():
    prog.wires(q=1)
    prog.rz(0, 2)


done = prog.compile(frv.machines.EXAMPLE)
prog
```
:::
:::{tab-item} 2. Measurements
A |T⟩ state is prepared and measured together with the qubit. Depending on the two outcomes, a rotation by π/4 and a Pauli
operator correct the result.

```{live}
:label: .qppm
done.qppm
```
:::
:::{tab-item} 3. Lattice surgery
Each joint measurement merges two blocks, extracts the checks for some rounds, decodes and splits.

```{live}
:label: .qec
done.qec
```
:::
:::{tab-item} 4. The schedule
The factory delivers the |T⟩ state, the gates have times, and a correction waits for its decoder.

```{live}
:label: .sysprog
done.sys
```
:::
::::

## All steps at once

```{live}
:label: From the rotation to the timed operations
done.rewriting
```

```{live}
done.verdict
```

What does the time go to? Change one number of the machine and compile again. Here the decoder is ten times faster:

```{live}
import dataclasses

fast = dataclasses.replace(frv.machines.EXAMPLE, decoder_latency_ns=1000)
prog.compile(fast).verdict
```
