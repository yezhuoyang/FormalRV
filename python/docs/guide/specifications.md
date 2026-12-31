# Specify a program

A specification is the part of the source that says what the program promises: what it needs, what it leaves behind,
what the measurements give, and what it costs.

```{live}
:label: A program with its specification
import formalrv as frv
from formalrv import c, dim, ket, pr, q

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def reset():
    prog.wires(q=1, c=1)
    prog.measure(0, into=c[0])
    with prog.when(c[0]):
        prog.x(0)


@prog.spec(reset)
def _():
    b = prog.forall(b=2)
    prog.requires(1 <= dim)
    prog.assumes(ket(b, q[0]))
    prog.ensures(ket(0, q[0]) & (c[0] == b))
    prog.outcomes(pr(c[0] == b) == 1)
    prog.resource(toffoli=0, t=0, clifford=1, rot=0, meas=1, depth=2, toffdepth=0, ops=2, qubits=1)


prog
```

| Clause | Says |
|---|---|
| `forall(b=2)` | for every b < 2 |
| `requires(…)` | conditions on the sizes |
| `assumes(state)` | the state before |
| `ensures(state)` | the state after, and what the records hold |
| `outcomes(…)` | the probabilities of the records |
| `resource(…)` | gates by kind, depth, and qubits |

In a specification, `ket(x, q[0:n])` is the number x on these wires, `plus(q[n])` and `minus(q[n])` are |+⟩ and |−⟩,
and `*` between states on different wires is the tensor product.

## A promise is not a proof

`lean.check` reads the source with Lean. It proves the cost at the sizes you give, and it states what the rest of the
specification means.

```{live}
lean = frv.Lean()
found = lean.check(prog)
print(found.resource_row)
```

```{live}
print(found.specification.kind)
```

`found.specification` is a definition: the exact statement that the program meets its specification. For this program the
library has the proof of that statement:

```{live}
:label: The theorem of the library, as a proof
lean.FormalRV.Examples.MeasureReset.reset_lands_in_zero()
```

To prove what your own program does to a state, use [`lean.prove`](proofs.md). A proof for all sizes is written in Lean, with
the [Hoare logic of the library](../concepts/hoare.md).

## See also

[Specifications in the `.prog` language](../reference/languages/prog.md) · [Deutsch–Jozsa, specified for every
n](../examples/deutsch-jozsa.md)
