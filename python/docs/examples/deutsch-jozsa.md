# Deutsch–Jozsa

A function hides a string a of n bits: it maps x to a·x mod 2. One call of the function is enough to read a.

```{live}
:label: The program and its specification, for every n
import formalrv as frv
from formalrv import c, dim, ite, ket, minus, pr, q, total

prog = frv.Prog()
prog.code(frv.surface(d=3))
n, a = prog.param.n, prog.param.a


@prog.define
def ones(n, a):
    return total(n, lambda i: (a >> i) % 2)


@prog.gadget
def oracle(n, a):
    prog.wires(q=n + 1)
    with prog.loop(0, n) as i:
        with prog.if_((a >> i) % 2 == 1):
            prog.cx(i, n)


@prog.program
def dj():
    prog.wires(q=n + 1, c=n)
    with prog.loop(0, n) as i:
        prog.h(i)
    prog.x(n)
    prog.h(n)
    prog.call(oracle, n, a, at=frv.IDENTITY)
    with prog.loop(0, n) as i:
        prog.h(i)
    with prog.loop(0, n) as i:
        prog.measure(i, into=c[i])
        with prog.when(c[i]):
            prog.x(i)


@prog.spec(dj)
def _():
    prog.requires(0 < n, n + 1 + n <= dim, a < 2**n)
    prog.assumes(ket(0, q[0 : n + 1]))
    prog.ensures(ket(0, q[0:n]) * minus(q[n]))
    prog.outcomes(pr(c[0:n] == a) == 1)
    prog.resource(toffoli=0, t=0, clifford=3 * n + 2 + ones(n, a), rot=0, meas=n, qubits=n + 1)


prog
```

The specification says it for all n: the records hold a with probability 1, the wires are |0⟩ again, and the number of
gates is 3n + 2 plus the number of ones in a. The condition of the oracle's `if_` is known when the program is compiled, so
the CNOT gates that a does not need are not there.

## The cost, proved

```{live}
lean = frv.Lean()
found = lean.check(prog, point={n: 4, a: 5})
print(found.cost)
print(found.resource_row)
```

## A state, proved

At n = 2 and a = 2, the program ends in |00⟩ and |−⟩, and the records are 0 and 1.

```{live}
:label: From |000⟩ to the answer
from formalrv.dirac import ket as start
from formalrv.dirac import minus as down

lean.prove(prog, start(0, 0, 0), {(0, 1): start(0, 0) @ down}, point={n: 2, a: 2})
```

## Compile

```{live}
prog.compile(frv.machines.EXAMPLE, point={n: 4, a: 5}).verdict
```
