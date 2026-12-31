# Read a compile step by step

`done.rewriting` is a compile as a derivation. Every gate becomes Pauli rotations; rotations meet and cancel; each one that
is left becomes measurements; these become lattice surgery, and then timed operations of the machine.

```{live}
:label: Which rule rewrote which line
import formalrv as frv

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def pair():
    prog.wires(q=2)
    prog.h(0)
    prog.cx(0, 1)


done = prog.compile(frv.machines.EXAMPLE)
done.rewriting
```

Point at a step. The view lights what the rule takes and what it makes, and the lines of the source that they go back to.
The steps are the compiler's own report, not a reconstruction.

## As text

```{live}
print(done.rewriting)
```

## Add words

The numbers of the steps are those of the text above. The view marks your words as comments.

```{live}
:label: The same compile with a comment
done.rewriting.annotate(
    "Two gates cost four measurement gadgets, because two of the six rotations cancel.",
    steps={3: "The last Z rotation of H is the inverse of the Z rotation in CX."},
)
```

A step of a gadget is named with it: `steps={"maj:2": "…"}`.

## See also

[Check a compile](check.md) · [The passes of the compiler](../reference/compiler.md)
