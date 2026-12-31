# Noise: where a program can fail

```python
import formalrv as frv
from formalrv import machines

prog = frv.Prog()
prog.code(frv.surface(d=3))


@prog.program
def pair():
    prog.wires(q=2, c=1)
    prog.h(0)
    prog.cx(0, 1)
    prog.measure(1, into=frv.c[0])


noise = prog.compile(machines.EXAMPLE).noise(logical=1e-6, magic=1e-5, idle=1e-7)
noise
```

As the last line of a cell this shows the `.qppm` with a spark at each place that can fail. One chooses a spark and a fault there: the page lights the outcomes that it makes wrong, and marks what is left at the end. A second view shows one round of error correction as a circuit with its physical channels. `print(noise)` has the numbers of the places.

## Two layers

* **Logical.** A logical measurement and a `|Y+⟩` fail with probability pL, a `|T⟩` or `|CCZ⟩` with pT, and one block in one round with pI. The other operations change only the classical frame. The compiler reports the places and follows each Pauli fault to the end of the program: `noise.locations[3].faults` has them, `fault.wrong` the outcomes of the program that change, `fault.error` what is left on its qubits, `fault.harmless` whether nothing is.
* **Physical.** `noise.round` is one round of the compiled schedule with the channels of a hardware profile, at the times of the schedule: `noise.round.faults` is the expected number of faults by origin, and `noise.round.stim` the circuit in the language of Stim, for a decoder. The profiles are `si1000`, `uniform_depolarizing`, `trapped_ion_qccd` and `neutral_atom`: `done.noise(hardware="neutral_atom")`; a constant of a profile is set by name, `done.noise(p=0.002)`.

The two are not joined. The rates pL, pT and pI are inputs, and they are the user's: the compiler does not know them, and the physical circuit does not give them without a decoder. Say so when you give a number, and do not invent a rate. The defaults of 1e-6 are examples.

## The bounds

With b the success probability of the program without noise (`success=`, 1 unless given):

* `noise.success - noise.loss`: Pr ≥ b − Σ q, whatever the noise is, also when faults depend on each other.
* `noise.success_at_least`: Pr ≥ exp(−Λ)·b with Λ = Σ q/(1 − q), when places fail independently.

Both are theorems of Lean about any program with such places. The counts come from the compiler and, for the blocks that wait, from the schedule as the resource VM checked it; without a machine these are not counted, and the text says that they are missing.

## Comments

```python
noise.annotate(
    "Every fault on the first measurement reaches the outcome.",
    locations={2: "A wrong outcome here flips the correction, and with it c[0]."},
)
```

The words stand beside the places, marked as comments of an AI. The page already says what each fault does; say why, and which places matter most. Check a claim in `noise.locations` before you write it.
