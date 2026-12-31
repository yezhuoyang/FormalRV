# The audited papers and the designs

Each paper's program was written in FormalRV, compiled, and its schedule replayed by the resource VM. The numbers come with the package. Quote them from here only, never from memory.

```python
import formalrv as frv

frv.papers
```

```python
frv.papers.gidney_2025
```

The first is a table of all. The second is the map of one paper: its program at each layer, what each operation costs, and where the time goes; its text has the numbers. The names: `gidney_ekera_2021`, `gidney_2025`, `jacinto_2026`, `alice_bob_ldpc`, `alice_bob_repetition`, `pinnacle_2026`, `beverland_2022`, `zhou_2025`, `cain_xu_2026`, `ionq_2026`. `frv.designs` are changed versions of some of them that need less: `ge2021_fixed`, `gidney_2025_fixed`, `cain_xu_fix_code`, `cain_xu_smaller_code`, `ionq_fixed`.

```python
found = frv.papers.gidney_2025
print(found.qubits, found.expected, found.result["stages"])
```

`result["stages"]` has the seconds of one run in the paper's own model and at each layer. `found.expected` is the expected time until the problem is solved, with the repetitions.

## How to say it

* The audit is an upper bound: the paper's program, compiled in this way, on a machine with the paper's parameters. It is no proof that the paper is wrong or that the algorithm needs so long.
* The paper and the audit often count different things: one run or all runs. The text says which. Compare like with like.
* Pass on `caveat`. It says what is assumed or not established.
* "not recorded" means that there is no checked schedule. Do not fill the gap.
* The layer at which the time jumps says where the difference comes from: `.qppm` is the reaction to measurements in series, `.qec` the rounds of the code, `.sysprog` the limits of the machine such as decoders, factories and routing. The details are on the map, which the person sees; you see only the numbers.
