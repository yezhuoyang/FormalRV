# Prove a program

Claim what a program does, with states as on paper. Lean reads the source, calculates the state after every command, and
proves the claim, or refuses it. You never write the proof, and a wrong claim does not get through.

This page needs [Lean](../start/install.md#add-lean).

```{live}
:label: Hoare logic or Dirac notation, linked with the circuit
import formalrv as frv
from formalrv import c
from formalrv.dirac import amp, i, ket, minus, plus, sqrt

prog = frv.Prog()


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


ψ = amp.α * ket(0) + amp.β * ket(1)
lean = frv.Lean()
teleported = lean.prove(
    prog,
    ψ @ ket(0, 0),
    {(a, b): ket(b, a) @ ψ / 2 for a in (0, 1) for b in (0, 1)},
)
teleported
```

## Read the view

* **Step by step** shows the program with the assertion between every two commands. **Derivation** shows the same proof as a
  tree of rules, as in a textbook on programming languages.
* **Hoare logic** writes `{P} C {Q}`. **Dirac notation** writes the states one below the other, as in a textbook on
  quantum computing.
* Point at a step. The gate and its line light up, and a note says which rule was used and why it applies here.
* The colours separate the assertions, the commands and the names of the rules.

## Write states

| Python | State |
|---|---|
| `ket(0, 1)` | \|01⟩, wire 0 first |
| `plus`, `minus` | \|+⟩ and \|−⟩ on one wire |
| `ψ @ ket(0, 0)` | registers side by side |
| `(ket(0, 0) + ket(1, 1)) / sqrt(2)` | a superposition |
| `i`, `omega`, `sqrt(2)`, fractions | exact amplitudes |
| `amp.α` | an unknown amplitude |

A symbol stands for every complex number, so the proof above covers every input state. There are no decimal numbers.

## Measurements

The records begin at 0. With records, the claim is a dictionary: for each value of `c[0], c[1], …`, the state in that case.
The states are not normalised. The squared norm is the probability of the case, here ¼ each. A case that you leave out
never happens.

## Let Lean calculate

Without a claim, Lean calculates the final state:

```{live}
print(lean.prove(prog, ψ @ ket(0, 0)).proof)
```

`steps=[…, state, …]` claims the states between the commands as well, to have a derivation checked that you wrote by hand.
`...` leaves one out.

## When Lean refuses

`ClaimError` names the first wrong place and the true state there. Here the two measured wires are exchanged:

```{live}
try:
    lean.prove(prog, ψ @ ket(0, 0), {(a, b): ket(a, b) @ ψ / 2 for a in (0, 1) for b in (0, 1)})
except frv.ClaimError as refused:
    print(refused)
```

A global phase counts: −|11⟩ is not |11⟩.

## Add words

The formulas come from Lean and cannot be changed. You, or [your agent](agent.md), can add comments to steps and group
them. The view marks them as comments.

```{live}
:label: The same proof with comments and in four parts
teleported.proof.annotate(
    "The unknown state leaves wire 0 and appears on wire 2.",
    steps={
        2: "Wires 1 and 2 now share a Bell pair.",
        4: "Now the four results of the measurements are equally likely.",
    },
    parts={
        "Share a Bell pair": (1, 2),
        "Turn to the Bell basis": (3, 4),
        "Measure": (5, 6),
        "Correct": (7, 9),
    },
)
```

## What the result holds

| Attribute | |
|---|---|
| `teleported.holds` | "✓ checked by Lean", and the assumptions if there are any |
| `teleported.axioms` | the axioms that the proof rests on |
| `teleported.proof` | the steps, the states and the rules |
| `teleported.source` | the theorem and its proof in Lean |

## Limits

`lean.prove` is for a fixed, small number of wires, with `x z h cx cz ccx rz`, measurements and `when`. The time grows with
the number of kets, not of wires: some 30 kets and 40 commands take less than a minute. A program with a size is proved at
one size, `point={n: 4}`. Prove a bigger program gadget by gadget, or [in Lean](lean.md) for all sizes.

## See also

[The Hoare logic](../concepts/hoare.md) · [`Lean` and `Proof` in the Python API](../reference/python/lean.md) ·
[Examples](../examples/index.md)
