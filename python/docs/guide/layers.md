# Lower layers

The compiler writes the three lower languages for you. Write them yourself to study one layer, or to try a construction
that the compiler does not have. A program of any layer compiles down from there.

## `.qppm`: Pauli-product measurements

```{live}
:label: A T gate by a magic state
import formalrv as frv
from formalrv import PLUS, T_STATE, X, Z, anc, ancilla, c, logic, m, q, surface, syndrome

qppm = frv.Qppm()
qppm.code(surface(d=3))


@qppm.program
def t_gate():
    qppm.wires(q=1, c=1)
    qppm.prepare(T_STATE, into=anc[0])
    qppm.measure(Z(q[0]) * Z(anc[0]), into=m[0])
    qppm.measure(X(anc[0]), into=m[1])
    with qppm.when(m[1]):
        qppm.frame(Z(q[0]))


qppm
```

A computation is a list of joint measurements of Pauli operators. `m[k]` are the outcomes, `anc[k]` the prepared states
(`T_STATE`, `CCZ_STATE`, `AUTO_CCZ_STATE`, `Y_STATE`), and `frame` changes the Pauli frame in software.

## `.qec`: code blocks and lattice surgery

```{live}
:label: Logical Z of one block, by lattice surgery
qec = frv.Qec(surface(d=3))


@qec.program
def read_z():
    qec.registers(blocks=1, c=6, ancilla=31)
    qec.alloc(ancilla[0:1])
    qec.prepare(PLUS, into=ancilla[0:1])
    qec.alloc(ancilla[1:7])
    seam = qec.merge(Z(logic[0]), link=ancilla[0:1], checks=ancilla[1:7], into=c[0:6])
    qec.extract(seam, rounds=3, using=ancilla[7:31], into=syndrome[0:24])
    qec.decode(syndrome[0:24], rounds=3)
    qec.decode(c[0:6], rounds=3)
    qec.split(seam)
    qec.frame(X(logic[0]), on=c[4:6])


qec
```

A joint measurement is a surgery: merge the blocks, extract the checks for some rounds, decode, and split.

```{live}
qec.compile(frv.machines.EXAMPLE).verdict
```

## `.sysprog`: timed operations of a machine

```{live}
:label: Two qubits on a machine, each operation with its time
from formalrv import data

sys = frv.Sys(frv.machines.EIGHT_QUBITS)


@sys.program
def bell():
    sys.registers(data=2, c=2)
    sys.h(data[0], at=0)
    sys.cnot(data[0], data[1], at=100)
    sys.measure_z(data[0], into=c[0], at=200)
    sys.measure_z(data[1], into=c[1], at=500)


@sys.spec(bell)
def _():
    sys.resource(qubits=2, runtime=1100)


sys
```

Every operation has a start time in nanoseconds. The resource VM checks that no qubit is used twice at one time, that
gates, decoders, factories and links stay within the machine, and that nothing reads a result before it exists. The
specification states the qubits and the time that the run may take.

```{live}
sys.compile().verdict
```

## Examples of every layer

`frv.examples` holds the small programs of the [website's Explorer](https://formalrv.org).

```{live}
from formalrv import examples

for name in dir(examples):
    example = getattr(examples, name)
    print(f"{name:17} .{example.layer:8} {example.title}")
```

## See also

[The four languages](../concepts/languages.md) · [`.qppm`](../reference/languages/qppm.md) ·
[`.qec`](../reference/languages/qec.md) · [`.sysprog`](../reference/languages/sysprog.md)
