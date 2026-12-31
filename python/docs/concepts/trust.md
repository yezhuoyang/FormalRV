# Proved, checked, assumed

A result of FormalRV rests on three kinds of evidence. Every view and every audit says which kind it shows.

| | What | By whom |
|---|---|---|
| **Proved** | what a program does; that the `.qppm` and the `.qec` mean the program; the gate counts; the success bounds | Lean's kernel |
| **Checked** | that a `.sysprog` fits its machine, with its qubits and its time | the resource VM, which shares no code with the compiler |
| **Assumed** | the machine, the factories, the physical error rates, and what a paper states without proof | written down as inputs or as hypotheses |

## Proved

A theorem is accepted by Lean's kernel, and rests on Lean's three standard axioms only. `theorem.axioms` lists them:

```{live}
import formalrv as frv

lean = frv.Lean()
lean.FormalRV.Arithmetic.cuccaro_adder_correct_full().axioms
```

You can check the library's main results without reading a proof. [Headline theorems](../reference/theorems.md) lists their
statements, and [the comparator](../development/comparator.md) checks that the library proves exactly these.

## Checked

The resource VM replays the schedule: no qubit is in two operations at once, no result is read before it is decoded, and gates,
decoders, factories, links and memory stay within the machine. It is a separate program, so an error in the compiler's
counting is not repeated in the check.

It does not follow quantum states. That a `.sysprog` does to the qubits what its `.qec` says is not proved.

## Assumed

* **Rates.** The probabilities that a logical operation or a magic state fails are inputs. FormalRV proves what follows
  from them.
* **Machines.** Times and capacities are the numbers of the machine description.
* **Papers.** An audit lists the premises that the paper gives without proof.

## In the other direction

A number for a program is an upper bound for this program, compiled in this way. It says nothing about the best possible
program, and a slower schedule is no lower bound.
