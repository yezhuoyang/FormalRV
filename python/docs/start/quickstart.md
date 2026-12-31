# Quickstart

This page writes a program, proves what it does, compiles it, and asks where it can fail. Run it in a notebook, one
block per cell. The last line of a cell shows an object as an interactive view.

## Write a program

```{live}
:label: The circuit and the text of the program, linked
import formalrv as frv
from formalrv import c

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def bell():
    prog.wires(q=2, c=1)
    prog.h(0)
    prog.cx(0, 1)
    prog.measure(1, into=c[0])


prog
```

`Prog` is one source file. `code` chooses the error-correcting code for the compiler. The decorated function is the
program: two wires `q`, one record `c`, and one statement per line.

## Prove what it does

This step needs [Lean](install.md#add-lean).

```{live}
:label: The proof in Hoare logic or in Dirac notation
from formalrv.dirac import ket, sqrt

lean = frv.Lean()
lean.prove(prog, ket(0, 0), {0: ket(0, 0) / sqrt(2), 1: ket(1, 1) / sqrt(2)})
```

The start is |00⟩. The claim is a dictionary: for each value of the record, the state in that case. The norm of a state is the
probability of its case, here ½ each.

Point at a step. Its gate lights up in the circuit, and a note says which rule was used and why it applies.

A wrong claim does not get through:

```{live}
try:
    lean.prove(prog, ket(0, 0), {0: ket(0, 0) / sqrt(2), 1: ket(1, 0) / sqrt(2)})
except frv.ClaimError as refused:
    print(refused)
```

## Compile it

```{live}
:label: Every pass of the compiler, and the verdict
done = prog.compile(frv.machines.EXAMPLE)
done
```

The program goes through [four layers](../concepts/languages.md): gates, Pauli-product measurements, lattice surgery on
code blocks, and timed operations on the machine. The resource VM replays the last one and gives the verdict:

```{live}
done.verdict
```

## Ask where it can fail

```{live}
:label: Every place that can fail. Choose a spark, then a fault
done.noise(logical=1e-6, magic=1e-5, idle=1e-7)
```

## Next

* [Interactive views](views.md): every kind of view on one page.
* [User guide](../guide/index.md): each of these steps in detail.
* [`tour.ipynb`](https://github.com/yezhuoyang/FormalRV/blob/main/python/notebooks/tour.ipynb): a notebook to run yourself.
