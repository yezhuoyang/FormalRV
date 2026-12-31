# Teleportation

Alice has a qubit in an unknown state. She and Bob share a Bell pair. She measures two qubits, sends him two bits, and he
has the state.

```{live}
:label: Wire 0 is the unknown qubit, wires 1 and 2 become the Bell pair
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


prog
```

## It is right for every state

The input is α|0⟩ + β|1⟩ with unknown α and β. The claim: whatever Alice measures, her wires hold her results and wire 2
holds the state. Each result has the probability ¼.

```{live}
:label: Press Dirac notation for the calculation as in a textbook on quantum computing
ψ = amp.α * ket(0) + amp.β * ket(1)
lean = frv.Lean()
lean.prove(
    prog,
    ψ @ ket(0, 0),
    {(a, b): ket(b, a) @ ψ / 2 for a in (0, 1) for b in (0, 1)},
)
```

## Its compile is right too

```{live}
:label: No measurement tells the compiled files from the source
done = prog.compile(frv.machines.EXAMPLE)
done.check()
```

```{live}
done.verdict
```

## Which faults reach Bob?

Choose place 1, in the first Hadamard gate, and place 11, in the CNOT gate that makes the Bell pair. The first fault flips
Alice's wire together with the record that she reads from it, so the correction still fits and Bob does not notice. The
second leaves an X on Bob's qubit, and no record shows it.

```{live}
:label: Choose a spark, then a fault
done.noise(logical=1e-6)
```
