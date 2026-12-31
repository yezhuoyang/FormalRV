# The long proofs of the library

`formalrv.proofs` has the proofs that a person asks for by name, laid out as in a textbook: the claim, then its theorems in order, each with a formula, the part of the program that it is about, and the theorems that its proof uses.

```python
import formalrv as frv

print(frv.proofs)
frv.proofs.shor
```

| Proof | Claim |
|---|---|
| `proofs.shor` | `Shor.prog` finds the order r with probability at least 4/(π²·K(N)): the multiplier, the state after each line of the program, the likely outcomes, continued fractions, the number of runs, the factor |
| `proofs.shor_by_eigenvectors` | the same algorithm by the eigenvectors of the multiplication, for circuits built in Lean |
| `proofs.compiler` | `DJ.prog` and its specification through all layers: measurements of Pauli products, surgeries on code blocks, the schedule, and faults |

As the last line of a cell each is a page: the program with the lines that a theorem is about, the theorems in order or as a map of which rests on which, and the exact statement that Lean checked. In text:

```python
shor = frv.proofs.shor
print(shor)  # the outline, with what it does not show
print(shor[8])  # one theorem: the formula, the words, Lean's statement, its axioms, its place
shor[8].after  # the theorems that its proof uses, by number
```

The statements, the axioms and the arrows are Lean's, recorded when the package was made. `proofs.shor.check(lean)` asks Lean about all of them again, in the person's own checkout; it takes about half a minute.

## Questions about them

Read the outline first, then the theorems that the question is about. The formula of a theorem is written for a reader; if the two differ, the statement of Lean is right. Each proof has a list "Not shown here": use it when somebody asks what is proved, and do not claim more. In particular no theorem says that a `.sysprog` does the same to the qubits as its `.qec`.

```python
shor.annotate(
    "A period hidden in the powers of a becomes a peak in the outcomes.",
    steps={
        8: "The second register is never read. It only separates the exponents by their power.",
        15: "This is the step that needs so many wires for the exponent.",
    },
)
```

The words stand beside the theorems, marked as comments of an AI. One or two sentences each: the idea, or why the step is needed. A person who wants to see such a step on a small case is best served by a program of a few wires and `lean.prove` (topic `proofs`).

The same page for a program of the person's own is `done.check()` (topic `compile`): Lean's proof that the compiled files mean the program.

For any other theorem, `lean.look_up("FormalRV.….name")` gives its statement, its axioms, its place and its source.
