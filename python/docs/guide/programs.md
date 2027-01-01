# Write a program

A `Prog` records one source file in the language `.prog`. Every statement is a method, a wire is a number, and no name
is written as a string. `q[0]` is another way to write wire 0.

```{live}
:label: Point at a shape or at a line
import formalrv as frv
from formalrv import c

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

`print(prog)` gives the text, `prog.write("teleport.prog")` a file, and `frv.Document.read("teleport.prog")` reads one.

## Statements

| Statement | Meaning |
|---|---|
| `wires(q=3, c=2)` | three qubits `q` and two measurement records `c` |
| `x(a)` `z(a)` `h(a)` | Pauli X, Pauli Z, Hadamard |
| `cx(a, b)` `cz(a, b)` | controlled X and Z; the last wire is the target |
| `ccx(a, b, t)` | the Toffoli gate |
| `rz(a, k)` | diag(1, e^(−2πi/2^(k+1))): `k = 0` is Z, `1` is S†, `2` is T† |
| `measure(a, into=c[k])` | measure in the Z basis and keep the result |
| `with when(c[k]):` | the block runs if the record is 1 |
| `with loop(lo, hi) as i:` | the block runs for lo ≤ i < hi |
| `with if_(condition):` | a condition on sizes and indices, known when the program is compiled |
| `call(gadget, …, at=…)` | another gadget, on wires that `at` places |
| `uncompute(gadget, …, at=…)` | its inverse |

For a measurement in the X basis, apply `h` first. For a reset, measure and apply `x` when the record is 1.

## Gadgets, sizes and loops

```{live}
:label: A gadget and a loop over the size n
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

`adder.param.n` declares a size, so this is one program for all `n`. A size gets its value when you compile or prove:
`adder.compile(machine, point={n: 4})`.

`at` says where the wires of the gadget are: `frv.shift(i)` moves them up by `i`. Without it they stay in place.

:::{tip}
A Python loop, `for i in range(3)`, writes the statements out. `prog.loop(0, 3)` keeps the loop in the program, and the
compiler keeps it down to the schedule. That is how a program with billions of operations stays small.
:::

## Expressions

Sizes, wires and records make expressions in the usual way.

| Python | Meaning |
|---|---|
| `q[0:n]`, `c[k]` | wires 0 to n − 1, record k |
| `(a >> i) % 2 == 1` | bit i of a; `(a >> i) & 1` is the same number |
| `2**n`, `1 << n` | the power 2^n |
| `total(2**n, lambda y: …)` | the sum over y < 2^n |
| `(0 < n) & (a < 2**n)` | both conditions hold |
| `ite(a == 0, 1, 2)` | 1 if a is 0, else 2 |

The methods only record. The compiler, not Python, decides whether the result is a program.

## See also

[The `.prog` language](../reference/languages/prog.md) · [`Prog` in the Python API](../reference/python/programs.md) ·
[Specify a program](specifications.md)
