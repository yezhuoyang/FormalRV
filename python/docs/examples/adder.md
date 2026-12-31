# An adder

The ripple-carry adder of [Cuccaro et al.](https://arxiv.org/abs/quant-ph/0410184) replaces b by a + b mod 2ⁿ with one
extra wire. It walks up the bits with `maj`, which leaves the carry on the next wire, and down again with `uma`, which
removes the carries and writes the sum.

```{live}
:label: The adder for every n, with its two gadgets
import formalrv as frv
from formalrv.dirac import amp, ket

prog = frv.Prog()
prog.code(frv.surface(d=3))
n = prog.param.n


@prog.gadget
def maj():
    prog.wires(q=3)
    prog.cx(2, 1)
    prog.cx(2, 0)
    prog.ccx(0, 1, 2)


@prog.gadget
def uma():
    prog.wires(q=3)
    prog.ccx(0, 1, 2)
    prog.cx(2, 0)
    prog.cx(0, 1)


@prog.program
def adder():
    prog.wires(q=2 * n + 1)
    with prog.loop(0, n) as i:
        prog.call(maj, at=frv.shift(2 * i))
    with prog.loop_down(n) as i:
        prog.call(uma, at=frv.shift(2 * i))


prog
```

Wire 0 is the first carry. Then the bits of b and a alternate: b₀ a₀ b₁ a₁ …

## Two bits, in superposition

`numbers(a, b)` writes two numbers of two bits on the wires. The adder works on both terms of a superposition at once:
1 + 3 = 0 and 2 + 3 = 1, modulo 4.

```{live}
:label: The carries appear on the way up and are gone at the end
def numbers(a, b):
    return ket(0, b % 2, a % 2, b // 2, a // 2)


lean = frv.Lean()
lean.prove(
    prog,
    amp.α * numbers(1, 3) + amp.β * numbers(2, 3),
    amp.α * numbers(1, 0) + amp.β * numbers(2, 1),
    point={n: 2},
)
```

## Every size

The proof above is for n = 2. For all n and all inputs, the library has a theorem about this circuit:

```{live}
print(lean.FormalRV.Arithmetic.cuccaro_adder_correct_full())
```

## What it costs

One source, compiled at three sizes:

```{live}
for size in (2, 4, 8):
    done = prog.compile(frv.machines.EXAMPLE, point={n: size})
    print(size, "bits:", done.verdict)
```

The loops stay loops in every layer. The compiled files do not grow with n:

```{live}
:label: The adder as Pauli-product measurements
done.qppm
```
