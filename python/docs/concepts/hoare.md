# The Hoare logic

A statement about a program has the form

$$\{P\}\; C\; \{Q\}$$

Read: if the state satisfies P before the command C, then it satisfies Q after it. P and Q are assertions about a
quantum state. In `.prog` they are the lines `assumes` and `ensures`; in Python, the start and the claim of `lean.prove`.

## The rules

A proof is built from one rule for each form of a command.

**Sequence.** Two commands meet at an assertion between them.

$$\frac{\{P\}\; C\; \{R\} \qquad \{R\}\; D\; \{Q\}}{\{P\}\; C;\, D\; \{Q\}}$$

**Gate.** A gate applies its matrix to the state.

$$\{\,|\psi\rangle = |\varphi\rangle\,\}\; U\; \{\,|\psi\rangle = U|\varphi\rangle\,\}$$

**Measurement.** The state splits into one branch for each result. A branch keeps its amplitude, so its squared norm is the
probability of the result.

$$\{\,|\psi\rangle = |\varphi\rangle\,\}\; \mathtt{measure}\ q \mapsto c\; \{\,|\psi_b\rangle = \Pi_b|\varphi\rangle \text{ and } c = b, \text{ for } b = 0, 1\,\}$$

**Condition on a record.** `when c:` acts in the branches with c = 1 and leaves the others alone.

$$\frac{\{P \wedge c = 1\}\; C\; \{Q\} \qquad P \wedge c = 0 \Rightarrow Q}{\{P\}\; \mathtt{when}\ c\!:\, C\; \{Q\}}$$

**Loop.** An assertion I(k) that each repetition carries on holds at the end.

$$\frac{\{I(k)\}\; C(k)\; \{I(k+1)\} \text{ for all } k < n}{\{I(0)\}\; \mathtt{for}\ 0 \le k < n\!:\, C(k)\; \{I(n)\}}$$

**Consequence.** Assume more, promise less.

$$\frac{P' \Rightarrow P \qquad \{P\}\; C\; \{Q\} \qquad Q \Rightarrow Q'}{\{P'\}\; C\; \{Q'\}}$$

## A proof, read in three ways

This program writes the parity of two qubits into a record, by a third qubit. The two qubits keep their superposition.

```{live}
:label: Step by step, as a derivation tree, or in Dirac notation
import formalrv as frv
from formalrv import c
from formalrv.dirac import amp, ket

prog = frv.Prog()


@prog.program
def parity():
    prog.wires(q=3, c=1)
    prog.cx(0, 2)
    prog.cx(1, 2)
    prog.measure(2, into=c[0])
    with prog.when(c[0]):
        prog.x(2)


start = (amp.α * ket(0, 0) + amp.β * ket(0, 1) + amp.γ * ket(1, 0) + amp.δ * ket(1, 1)) @ ket(0)
lean = frv.Lean()
lean.prove(
    prog,
    start,
    {
        0: (amp.α * ket(0, 0) + amp.δ * ket(1, 1)) @ ket(0),
        1: (amp.β * ket(0, 1) + amp.γ * ket(1, 0)) @ ket(0),
    },
)
```

* **Hoare logic, step by step.** The program with an assertion between every two commands.
* **Hoare logic, derivation.** The same proof as a tree: each rule above, with its premises over the line.
* **Dirac notation.** The states one below the other, for a reader who knows Nielsen and Chuang and not Hoare.

## What Lean checks

The rules are theorems in Lean about the exact density-matrix semantics of commands. A proof on these pages is a Lean proof
that uses them; the page only draws it. In Lean, a triple is written the same way:

```{live}
print(lean.FormalRV.QParamSpec.Hoare.Triple.range())
```

[The library's guide to the logic](https://github.com/yezhuoyang/FormalRV/tree/main/FormalRV/QParamSpec/Hoare) lists the notation,
the rules and the tactics.
