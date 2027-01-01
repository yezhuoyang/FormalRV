# Compiling, and what the machine needs

```python
import dataclasses

import formalrv as frv
from formalrv import machines

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def pair():
    prog.wires(q=2)
    prog.h(0)
    prog.cx(0, 1)


done = prog.compile(machines.EXAMPLE)
done
```

As the last line of a cell this shows every pass, what it changed, and the verdict. Its text gives the verdict, the length of each layer, and the peak use of each resource against the machine.

* `done.verdict.valid`, `.qubits` (peak of physical qubits), `.seconds` (time of one run), `.report` (everything).
* `done.prog`, `done.qppm`, `done.qec`, `done.sys` are programs, drawn as the last line of a cell.
* `prog.compile(machine, point={n: 4})` for a program with sizes. Without a machine the compile stops at `.qec`.
* A line `note:` in `print(done)` is often a mistake in the program: a record read before it is written, or a size that has a value and is not used (a distance belongs to `prog.code`). Repair it or tell the person.
* `prog.code(frv.surface(d=5))` sets the code and its distance. The compiler does not choose the distance for an error rate, and the verdict says nothing about the logical error rate.

## Step by step

```python
done.rewriting
```

This is the compile as a derivation: every gate becomes Pauli rotations, rotations meet and cancel, each one that is left becomes measurements, these become lattice surgery and then timed system calls. Each step names its rule and the lines of the source that it goes back to, and on the page it lights what it takes and what it makes in the drawing. The steps are the compiler's own report. `print(done.rewriting)` has their numbers.

A question about a compile is answered there, as for a proof: words beside the steps, which the page marks as comments.

```python
done.rewriting.annotate(
    "Two gates cost four measurement gadgets, because two of the six rotations cancel.",
    steps={3: "The last Z rotation of H is the inverse of the Z rotation in CX."},
)
```

The steps of a gadget are named with it: `steps={"adder:2": "…"}`. Check a claim in the steps before you write it.

## Is the compiled program still the same program?

```python
proof = done.check()
proof
```

Lean reads the `.prog`, the `.qppm` and the `.qec` of this compile, compares them with its own copy of the compiler's rules, and proves that no measurement of the program's qubits and records tells the compiled files from the source. The page has the theorems in order, beside the files; `print(proof)` is the same as text. It takes about ten seconds for a few gates and a minute for an adder of four bits.

* It is about these files at these sizes, not about what the program does. For that there is `lean.prove` (topic `proofs`). Together they say what the compiled program does.
* The `.qec` is included for `surface(d=3)`; with another code the proof ends at the `.qppm`. Nothing is proved about the `.sysprog`: the resource VM replays it.
* `LeanError` says why there is no proof. A rotation by a small angle, for example, is not covered. "Lean's copy of the rules gives another .qppm" would be an error of the compiler: say so, and show the program.
* `proof.annotate("…", steps={3: "…"})` puts comments beside the theorems, as for the long proofs (topic `library`).

## Other machines

`machines.EXAMPLE` is a small machine: 9,739 qubits, one factory for magic states, five decoders. Another one:

```python
bigger = dataclasses.replace(
    machines.EXAMPLE, qubits=20_000, decoders=10, qubit_routing_bandwidth=32
)
prog.compile(bigger).verdict
```

`print(machines.EXAMPLE)` lists the fields: `qubits`, `decoders`, `factories`, `classical_data_bandwidth` (bits/µs), `qubit_routing_bandwidth` and `ancilla_bandwidth` (qubits/µs), `max_parallel_gates`, and the times of the operations in ns. To see what limits a program, change one of them and compile again. `machines.EXAMPLE` allows one gate at a time (`max_parallel_gates=1`): the time falls when it is raised only if the schedule can use it, so measure it.

## How to say it

"857 qubits and 3.2 ms on the example machine, d = 3" is a verdict of the VM about one schedule: an upper bound. It is no statement that the algorithm needs this much, and none about errors. Do not multiply a small program up to a large one, and do not compare it with a paper on other terms.

## If it is refused

`CompileError` has the message of the stage. Read it as a fact about the program, not as an obstacle:

* *"the program needs more qubits than the machine has"*, *"… live ancillas … exceed"*, *"capacity"*: the machine is too small. Say which resource, and by how much.
* *"… a check that the compiler makes of its own listing"*: the compiler could not follow the sizes. Write the program for one size, with a Python loop. If that is refused too, it is an error of the compiler: say so, and show the program.
* A gadget name with a file and a line: the statement there is wrong.

`error.compilation` holds the stages up to the refusal and can be shown.
