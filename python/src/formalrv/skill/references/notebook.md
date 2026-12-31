# FormalRV in a notebook

One step per cell. The blocks here run one after the other, each in a few seconds. Write an object as the last line of a cell, not `print` of it: the person then gets the interactive page, and you get its text.

```python
import formalrv as frv
from formalrv import c, q
from formalrv.dirac import amp, ket, sqrt
```

`formalrv.dirac.ket` is for proofs. `formalrv.ket` is for a `spec` inside a program. They are different: import the first one in a notebook that proves something, and write `frv.ket` in a `spec`.

## A program

```python
bell = frv.Prog()
bell.code(frv.surface(d=3))


@bell.program
def pair():
    bell.wires(q=2)
    bell.h(0)
    bell.cx(0, 1)


bell
```

`prog.wires(q=, c=)` counts qubits and records. The gates are `x z h cx cz ccx`, and `rz(wire, k)`, which is diag(1, e^(-2πi/2^(k+1))): k = 1 is S†, k = 2 is T†. `measure(0, into=c[0])` reads a qubit, `with prog.when(c[0]):` acts on the result. Loops, gadgets, sizes and specifications: topic `programs`. The variable of the `Prog` and the name of the program must differ, or the second hides the first.

## What it does, proved

```python
lean = frv.Lean()
lean.prove(bell, ket(0, 0), (ket(0, 0) + ket(1, 1)) / sqrt(2))
```

The first state is the start, the second is the claim. The proof is written by Lean and shown step by step beside the circuit. Leave the claim out, and Lean calculates the end. `amp.α * ket(0) + amp.β * ket(1)` is an unknown qubit, `@` puts registers side by side. With records, the claim is a dictionary from their values to states: topic `proofs`. `frv.Lean()` needs a FormalRV checkout with a built library in `FORMALRV_HOME`. If there is none, say so; do not install one.

## What it costs on a machine

```python
done = bell.compile(frv.machines.EXAMPLE)
done
```

`done.verdict` has `valid`, `qubits` and `seconds`; `done.qppm`, `done.qec` and `done.sys` are the lower layers, each drawn as the last line of a cell. The numbers are upper bounds for this program, compiled in this way, on this machine: topic `compile`. Three more pages belong to a compile: `done.rewriting`, which rule rewrote which line; `done.check()`, Lean's proof that the compiled files mean the program; and `done.noise()`, where it can fail (topic `noise`).

## What the audits found

```python
frv.papers
```

`frv.papers.gidney_2025` is one of them, `frv.designs` are the improved ones: topic `results`.

## A question about a proof

It is answered in the proof, with words beside its steps: topic `explain`.
