# Check a compile

A compiler can have errors. `done.check()` asks Lean to prove that the files of this very compile mean your program.

This page needs [Lean](../start/install.md#add-lean).

```{live}
:label: The theorems beside the files
import formalrv as frv

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def pair():
    prog.wires(q=2)
    prog.h(0)
    prog.cx(0, 1)


done = prog.compile(frv.machines.EXAMPLE)
done.check()
```

Lean reads the `.prog`, the `.qppm` and the `.qec`, compares them with its own copy of the compiler's rules, and applies the
theorems about these rules. The conclusion: no measurement of the program's qubits and records tells the compiled files
from the source.

A few gates take about ten seconds, an adder of four bits about a minute.

## What it covers

| | |
|---|---|
| `.prog` → `.qppm` | proved |
| `.qppm` → `.qec` | proved for `surface(d=3)`; with another code the proof ends at the `.qppm` |
| `.qec` → `.sysprog` | not proved: the [resource VM](../reference/vm.md) replays the schedule on the machine |
| Rotations by a small angle | not covered: they are approximated by the compiler |

It is about these files at these sizes. It does not say what the program is for: that is
[`lean.prove`](proofs.md). Together the two say what the compiled program does.

## When there is no proof

`LeanError` says why. A message such as *Lean's copy of the rules gives another .qppm* would be an error of the compiler.
Please [report it](https://github.com/yezhuoyang/FormalRV/issues) with the program.

## See also

[What is proved, checked and assumed](../concepts/trust.md) ·
[One program through the whole compiler](../examples/compiler.md)
