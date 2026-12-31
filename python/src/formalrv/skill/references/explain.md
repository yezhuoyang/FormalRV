# Explaining a proof

The formulas of a proof come from Lean and stay as they are. You add words, and you may group steps. Both are marked on the page as comments that Lean has not checked. So a question about a proof is answered in the proof, by a cell with `annotate`, and your last message is one or two sentences.

First read the proof: `print(theorem.proof)` has the numbered steps and the state after each. Find the variable that holds the theorem; if there is none, the output of the cell is in `_` or `Out`.

```python
import formalrv as frv
from formalrv.dirac import amp, ket

lean = frv.Lean()
prog = frv.Prog()


@prog.program
def swap():
    prog.wires(q=2)
    prog.cx(0, 1)
    prog.cx(1, 0)
    prog.cx(0, 1)


state = amp.α * ket(0, 1) + amp.β * ket(1, 0)
swapped = lean.prove(prog, state, amp.α * ket(1, 0) + amp.β * ket(0, 1))
print(swapped.proof)
```

```python
swapped.proof.annotate(
    "Three CNOT gates exchange two qubits.",
    steps={
        1: "Wire 1 now holds the parity of both bits, which is 1 in both kets.",
        2: "Adding the parity to wire 0 gives it the other bit.",
        3: "Adding wire 0 to the parity leaves the first bit on wire 1.",
    },
    parts={"Write the parity": 1, "Read it back on both wires": (2, 3)},
)
```

* `summary` (the first argument): what the proof shows and the idea, in one or two sentences.
* `steps`: words for steps, by their number; `"2a"` is a fact below the program. One short sentence each: what the step does to this state, and why it is there. Do not repeat the formula, and do not name the rule, which the page explains already.
* `parts`: the short version. Each title stands for the steps from the first to the last number, in order, and together they cover all steps outside of `when` blocks. The states between them are Lean's. Three to five parts are good.

"Explain step 4": `steps={4: …}` alone. "Too long", "simplify": `parts`, with a `summary`. "Explain it": all three. For a physicist write about amplitudes, branches and phases; for a person from programming languages about the assertion before and after, the rule, and the invariant of a loop.

Words must be true of this proof. Check a claim in the steps before you write it. Do not say that something is proved that the theorem does not say: it speaks about the given start, at the given size.
