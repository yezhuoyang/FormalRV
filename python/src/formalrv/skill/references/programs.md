# Writing a program: `Prog`

Every statement is a method that records one line. Wires are numbers, records are `c[k]`. Nothing is a string.

```python
import formalrv as frv
from formalrv import c, dim, ket, pr, q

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


prog
```

| Statement | Meaning |
|---|---|
| `x(a) z(a) h(a)` | Pauli X and Z, Hadamard |
| `cx(a, b) cz(a, b) ccx(a, b, t)` | the last wire is the target; `ccx` is the Toffoli gate |
| `rz(a, k)` | diag(1, e^(-2πi/2^(k+1))): k = 0 is Z, 1 is S†, 2 is T†. `z` and then `rz(a, 1)` is S |
| `measure(a, into=c[k])` | Z basis. For X, `h` first |
| `with when(c[k]):` | the block runs if the record is 1 |
| `with loop(lo, hi) as i:` | lo ≤ i < hi |
| `with if_(cond):` | a condition on sizes and indices, known when the program is compiled |
| `call(gadget, …, at=frv.IDENTITY)` | a gadget on the same wires; `at=frv.shift(n)` moves them up by n |
| `uncompute(gadget, …, at=…)` | its inverse |

There is no reset: measure, and `x` when the record is 1. A wire that is measured twice needs two records.

## A gadget, a size and a loop

```python
adder = frv.Prog()
adder.code(frv.surface(d=3))
n = adder.param.n


@adder.gadget
def maj(a, b, carry):
    adder.wires(q=3)
    adder.cx(carry, b)
    adder.cx(carry, a)
    adder.ccx(a, b, carry)


@adder.program
def majority():
    adder.wires(q=n + 2)
    with adder.loop(0, n) as i:
        adder.call(maj, 0, 1, 2, at=frv.shift(i))


adder
```

`prog.param.n` is a size: a program for all n. A Python loop, `for i in range(3)`, writes the statements out instead. If only one size matters, write it out: such a program always compiles, and Lean follows it step by step. A program with a size is compiled with `point={n: 4}`.

## A specification

It says what the program promises, for all sizes, in the source itself.

```python
reset = frv.Prog()
reset.code(frv.surface(d=3))


@reset.program
def to_zero():
    reset.wires(q=1, c=1)
    reset.measure(0, into=c[0])
    with reset.when(c[0]):
        reset.x(0)


@reset.spec(to_zero)
def _():
    b = reset.forall(b=2)
    reset.requires(1 <= dim)
    reset.assumes(ket(b, q[0]))
    reset.ensures(ket(0, q[0]) & (c[0] == b))
    reset.outcomes(pr(c[0] == b) == 1)


reset
```

Here `ket(x, q[0:n])` is the number x on these wires, `plus(q[n])` and `minus(q[n])` are |+⟩ and |−⟩, `*` between states on different wires is the tensor product. `dim` is the number of wires around the program. A specification is a promise and no proof: say so. `lean.check(prog, point={n: 4})` proves the gate count and the `resource` line at a size; `lean.prove` proves what a program does to a state.
