# The three lower languages

One usually gets them from the compiler: `done.qppm`, `done.qec`, `done.sys`, and `print(done.qppm)` for the text. Write them directly to study one layer. Any layer compiles down from there.

```python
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

In `.qppm` a computation is a list of joint Pauli measurements. `m[k]` are the outcomes, `frame` changes a Pauli frame in software, `anc[k]` holds prepared states: `T_STATE`, `CCZ_STATE`, `AUTO_CCZ_STATE`, `Y_STATE`.

```python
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


qec.compile(frv.machines.EXAMPLE)
```

In `.qec` a joint measurement is lattice surgery on code blocks: merge, rounds of checks, decode, split. `.sysprog` (`frv.Sys(machine)`) gives every physical operation a time; it is long and is best read from the compiler. `frv.examples` has small programs of every layer: `dir(frv.examples)`, then `frv.examples.joint_zz`. `prog.explore()` opens a program of any layer in an editor that compiles it.
