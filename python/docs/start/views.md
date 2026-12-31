# Interactive views

FormalRV draws programs, proofs and compiles. Write one of these objects as the last line of a cell in a notebook, or
save it as a web page with `Path("view.html").write_text(x.page())`. All frames below are live.

```{live}
:hide-output:
:hide-code:
import formalrv as frv
from formalrv import c
from formalrv.dirac import amp, ket

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def teleport():
    prog.wires(q=3, c=2)
    prog.h(1)
    prog.cx(1, 2)
    prog.cx(0, 1)
    prog.h(0)
    prog.measure(1, into=c[0])
    prog.measure(0, into=c[1])
    with prog.when(c[0]):
        prog.x(2)
    with prog.when(c[1]):
        prog.z(2)


ψ = amp.α * ket(0) + amp.β * ket(1)
lean = frv.Lean()
theorem = lean.prove(
    prog,
    ψ @ ket(0, 0),
    {(a, b): ket(b, a) @ ψ / 2 for a in (0, 1) for b in (0, 1)},
)
done = prog.compile(frv.machines.EXAMPLE)
```

| View | Write | Guide |
|---|---|---|
| [A program](#a-program) | `prog` | [Programs](../guide/programs.md) |
| [A proof](#a-proof) | `lean.prove(prog, …)` | [Proofs](../guide/proofs.md) |
| [The compiler, pass by pass](#the-compiler-pass-by-pass) | `done` | [Compile](../guide/compile.md) |
| [The compile as a derivation](#the-compile-as-a-derivation) | `done.rewriting` | [Step by step](../guide/rewriting.md) |
| [The proof of a compile](#the-proof-of-a-compile) | `done.check()` | [Check a compile](../guide/check.md) |
| [Noise](#noise) | `done.noise()` | [Noise](../guide/noise.md) |
| [The lower layers](#the-lower-layers) | `done.qppm`, `done.qec`, `done.sys` | [Lower layers](../guide/layers.md) |
| [A long proof](#a-long-proof) | `frv.proofs.shor` | [Shor](../examples/shor.md) |

## A program

The circuit and the text are linked: point at a gate or at a line.

```{live}
:hide-code:
:label: prog
prog
```

## A proof

Teleportation of an unknown qubit, for every α and β. One button switches between the style of a textbook on program
logics and Dirac notation. Each step names its rule and lights its gate.

```{live}
:hide-code:
:label: lean.prove(prog, start, end)
theorem
```

## The compiler, pass by pass

```{live}
:hide-code:
:label: done
done
```

## The compile as a derivation

Which rule rewrote which line, from the gates to the timed operations.

```{live}
:hide-code:
:label: done.rewriting
done.rewriting
```

## The proof of a compile

Lean's proof that the compiled files of this very compile mean the program.

```{live}
:hide-code:
:label: done.check()
done.check()
```

## Noise

Every place that can fail. Choose one and a fault there; the view follows it to the end of the program.

```{live}
:hide-code:
:label: done.noise(logical=1e-6)
done.noise(logical=1e-6)
```

## The lower layers

::::{tab-set}
:::{tab-item} .qppm
Pauli-product measurements.

```{live}
:hide-code:
:label: done.qppm
done.qppm
```
:::
:::{tab-item} .qec
Code blocks and lattice surgery.

```{live}
:hide-code:
:label: done.qec
done.qec
```
:::
:::{tab-item} .sysprog
Operations of the machine, each with its time.

```{live}
:hide-code:
:label: done.sys
done.sys
```
:::
::::

## A long proof

Shor's algorithm, from the multiplier to the number of runs. Each step is a theorem of Lean.

```{live}
:hide-code:
:label: frv.proofs.shor
frv.proofs.shor
```
