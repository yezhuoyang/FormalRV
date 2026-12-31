# Noise

`done.noise()` shows where a compiled program can fail, what each fault does to the result, and how much of the success is
left.

```{live}
:label: Choose a spark, then a fault
import formalrv as frv
from formalrv import machines

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def pair():
    prog.wires(q=2, c=1)
    prog.h(0)
    prog.cx(0, 1)
    prog.measure(1, into=frv.c[0])


noise = prog.compile(machines.EXAMPLE).noise(logical=1e-6, magic=1e-5, idle=1e-7)
noise
```

Each spark is a place that can fail. Choose one and a fault there: the view follows the fault to the end of the program and
marks the outcomes that become wrong. Names are those of the `.qppm`: the records of your program come after those that the
compiler added. A second view shows one round of error correction as a circuit with its physical
noise.

## Two layers

**Logical.** A logical measurement and a |Y⟩ state fail with the probability `logical`, a |T⟩ or |CCZ⟩ state with
`magic`, and one block in one round with `idle`. The other operations change only the classical frame, which does not fail.

```{live}
place = noise.locations[1]
print(place.what)
for sizes, faults in place.faults:
    for fault in faults:
        print(" ", fault)
```

**Physical.** `noise.round` is one round of the compiled schedule with the channels of a hardware profile.

```{live}
print(noise.round)
```

The profiles are `si1000`, `uniform_depolarizing`, `trapped_ion_qccd` and `neutral_atom`:
`done.noise(hardware="neutral_atom")`. Set a constant of a profile by its name: `done.noise(p=0.002)`. `noise.round.stim` is
the circuit in the language of [Stim](https://github.com/quantumlib/Stim).

:::{important}
The rates `logical`, `magic` and `idle` are yours. The compiler does not know them, and the physical circuit does not give them
without a decoder. The defaults are examples.
:::

## The bounds

Let b be the success probability without noise (`success=`, 1 unless given), and let q be the probabilities at the places
that can fail.

| | Bound | Holds |
|---|---|---|
| `noise.success - noise.loss` | Pr ≥ b − Σ q | for any noise, also when faults depend on each other |
| `noise.success_at_least` | Pr ≥ b · e^(−Λ) with Λ = Σ q/(1 − q) | when the places fail independently |

Both are theorems of Lean about every program with such places. The number of places comes from the compiler, and for blocks
that wait, from the schedule that the resource VM checked.

```{live}
print(noise)
```

## See also

[`Noise` in the Python API](../reference/python/compile.md) · [What is proved, checked and assumed](../concepts/trust.md)
