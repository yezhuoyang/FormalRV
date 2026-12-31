# Proving what a program does: `lean.prove`

You write states as on paper. Lean reads the program's own source, calculates the state after every command, and proves the claim, or refuses it. You never write the proof, and you cannot get a wrong claim through.

```python
import formalrv as frv
from formalrv import c
from formalrv.dirac import amp, i, ket, minus, plus, sqrt

lean = frv.Lean()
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
teleported = lean.prove(
    prog,
    ψ @ ket(0, 0),
    {(a, b): ket(b, a) @ ψ / 2 for a in (0, 1) for b in (0, 1)},
)
teleported
```

* **States.** `ket(0, 1)` is |01⟩, wire 0 first. `@` puts registers side by side, wires in order. `+ - *` and `/`. Amplitudes are exact: whole numbers, fractions, `i`, `omega` = e^(iπ/4), `sqrt(2)`, and symbols such as `amp.α`. A symbol stands for every complex number, so one proof covers every input. There are no decimal numbers.
* **Records.** They begin at 0. With records, the end is a dictionary: the values of `c[0], c[1], …` give the state for these results. For one record the key is a number. A result that is missing never happens. The states are not normalised: the squared norm is the probability of the result, here 1/4 each.
* **Without an end** Lean calculates it. Do this first if you are not sure, then claim what you read.
* **`steps=[..., state, ...]`** also claims the states between the commands: the first one after the first command, `...` leaves one out. Use it if the person has written a derivation by hand and wants it checked.
* **`point={n: 4}`** for a program with a size. The proof is for that size only. Say so.

The result has `.holds` ("✓ checked by Lean"), `.axioms`, `.proof` (the steps) and `.source` (the theorem in Lean). As the last line of a cell it is the interactive page.

## If Lean refuses

`ClaimError` names the first wrong place and the true state there:

```python
try:
    lean.prove(prog, ψ @ ket(0, 0), {(a, b): ket(a, b) @ ψ / 2 for a in (0, 1) for b in (0, 1)})
except frv.ClaimError as refused:
    print(refused)
```

Compare the two states. Either the claim is wrong (here the two measured wires were exchanged), or the program is. Tell the person which one, and repair that one. Never change the claim until Lean is content without understanding why: the claim is what the person wanted.

A global phase counts: −|11⟩ is not |11⟩. If the program differs by a phase only, claim the state with the phase, and say that no measurement sees it.

## What it can do

Programs of a fixed, small number of wires, with `x z h cx cz ccx rz`, measurements and `when`. The time grows with the number of kets, not of wires: up to some 30 kets and 40 commands take less than a minute. Bigger programs are proved in parts, one gadget as a program of its own. A statement for every n needs a proof in Lean itself: topic `lean`.

Good claims to offer: a gadget on unknown amplitudes; an oracle on `plus @ plus @ minus`; a preparation from |0…0⟩; the probability of each result, from the norms.
