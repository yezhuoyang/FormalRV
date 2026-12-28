# formalrv for Python

Write fault-tolerant quantum programs in Python, compile them with the FormalRV compiler, check the
result with its resource VM, and draw them as on [formalrv.org](https://formalrv.org).

```python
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

print(prog)      # the .prog source
prog.show()      # the drawing, in a browser; in a notebook, write `prog` in a cell
```

Given a `frv.Machine`, `prog.compile(machine)` goes through all four layers and returns each one, with the
VM's verdict:

```python
done = prog.compile(machine)
done.qec.show()
done.verdict     # RESOURCE_VALIDATED: 18 qubits, 3.6875e-05 s
```

## One class for each language

| Class | Language | A few of its statements |
|---|---|---|
| `Prog` | `.prog`: circuits on wires | `x` `h` `cx` `ccx` `rz` `measure` `call` `loop` `when` `if_` |
| `Qppm` | `.qppm`: Pauli-product measurements | `measure` `frame` `prepare` `rotate` `parity` |
| `Qec` | `.qec`: code blocks and lattice surgery | `alloc` `merge` `extract` `decode` `split` `frame` |
| `Sys` | `.sysprog`: timed operations on a machine | `h` `cnot` `route` `measure_z` `decode` `call`, each with `at=` |

Every statement is one method.  A decorated function names a gadget or a program, and its parameters are the
gadget's formals.  Names, registers and codes are Python objects, so a program contains no strings:

| Python | Meaning |
|---|---|
| `n = prog.param.n` | declares the parameter `n` |
| `q[0:n]`, `c[k]` | wires 0 to n - 1, record slot k |
| `with prog.loop(0, n) as i:` | repeats the block for 0 ≤ i < n |
| `ket(x, q[0:n]) * plus(q[n])` | \|x⟩ on the first n wires, \|+⟩ on wire n |
| `total(2**n, lambda y: ...)` | the sum over y < 2^n |
| `(0 < n) & (a < 2**n)` | both conditions hold |

The methods only record statements.  The compiler, not Python, decides whether the result is a program.

## Install

The package needs Python 3.10 or later and no other package.

```sh
pip install ./python
```

The programs of the compiler and the VM are looked for in the package's `bin/` directory, then in the FormalRV
checkout named by `FORMALRV_HOME`, then on `PATH`.  A wheel for one platform carries them in `bin/`
(`formalrv-qppm`, `formalrv-qec`, `formalrv-sys`, `formalrv-vm`, `nexpr_canon`, and on Windows
`libgmp-10.dll`), so nothing else has to be installed:

```sh
pip wheel ./python --no-deps --config-settings=--build-option=--plat-name=win_amd64
```

Tests: `pip install "./python[dev]"`, then `pytest python`.
