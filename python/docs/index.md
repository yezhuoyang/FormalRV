---
html_theme.sidebar_secondary.remove: true
---

# FormalRV documentation

:::{rst-class} lead
Write a fault-tolerant quantum program in Python, prove in Lean what it does, compile it to a timed schedule on a
machine, and look at every step.
:::

```sh
pip install "formalrv[notebook]"
```

::::::{grid} 1 2 3 3
:gutter: 3

:::::{grid-item-card} Get started
:link: start/index
:link-type: doc

Install the package, write a first program, and see all interactive views in one place.
:::::

:::::{grid-item-card} User guide
:link: guide/index
:link-type: doc

Programs, proofs, compilation, noise, the lower layers and the AI agent, one page each.
:::::

:::::{grid-item-card} Examples
:link: examples/index
:link-type: doc

Teleportation, an adder, Deutsch–Jozsa, Shor's algorithm, and audited papers.
:::::

:::::{grid-item-card} Concepts
:link: concepts/index
:link-type: doc

The four languages, the Hoare logic, and what is proved, checked and assumed.
:::::

:::::{grid-item-card} Reference
:link: reference/index
:link-type: doc

The Python API, the languages, the machine description, the resource VM and the theorems.
:::::

:::::{grid-item-card} Development
:link: development/index
:link-type: doc

Build from source, the architecture of the repository, and how to contribute.
:::::
::::::

## One program, three questions

Every frame in this documentation is live. Point at a step or a gate, press the buttons, open it on a page of its own.
In a notebook you get the same views of your own programs.

```{live}
:hide-output:
import formalrv as frv
from formalrv.dirac import ket, sqrt

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def bell():
    prog.wires(q=2)
    prog.h(0)
    prog.cx(0, 1)
```

**What does it do?** Claim the final state as on paper. Lean calculates the state after every gate and proves the
claim, or names the first wrong place.

```{live}
:label: The proof, step by step. Switch between Hoare logic and Dirac notation
lean = frv.Lean()
lean.prove(prog, ket(0, 0), (ket(0, 0) + ket(1, 1)) / sqrt(2))
```

**How is it compiled?** Every rule of the compiler, from the gates to the timed operations of the machine.

```{live}
:label: The compile as a derivation
done = prog.compile(frv.machines.EXAMPLE)
done.rewriting
```

**What does it cost?** The resource VM, a separate program, replays the schedule on the machine.

```{live}
done.verdict
```

```{toctree}
:hidden:

start/index
guide/index
examples/index
concepts/index
reference/index
development/index
```
